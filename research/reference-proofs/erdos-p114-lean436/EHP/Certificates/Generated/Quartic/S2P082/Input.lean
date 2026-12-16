module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P082

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 82) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14069186) 24) (Dyadic.ofIntWithPrec (-13699716) 24)), (.Icc (Dyadic.ofIntWithPrec (-9581738) 24) (Dyadic.ofIntWithPrec (-9260263) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16395834 24) (Dyadic.ofIntWithPrec 16990910 24)), (.Icc (Dyadic.ofIntWithPrec 7239183 24) (Dyadic.ofIntWithPrec 7792175 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8289422 24) (Dyadic.ofIntWithPrec 8704277 24)), (.Icc (Dyadic.ofIntWithPrec 341591 24) (Dyadic.ofIntWithPrec 750051 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18080015) 24) (Dyadic.ofIntWithPrec (-17981689) 24)), (.Icc (Dyadic.ofIntWithPrec (-3202879) 24) (Dyadic.ofIntWithPrec (-3102758) 24))⟩
  F := (18361519 / 16777216)
  G := (8596119 / 16777216)
  gamma := (13950013 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P082

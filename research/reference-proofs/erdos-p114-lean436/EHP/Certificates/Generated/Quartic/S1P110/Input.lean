module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P110

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 110) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16978201) 24) (Dyadic.ofIntWithPrec (-16578610) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 25390366 24) (Dyadic.ofIntWithPrec 26219847 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11393827 24) (Dyadic.ofIntWithPrec 11931773 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-25909465) 24) (Dyadic.ofIntWithPrec (-25694530) 24)), (.singleton 0)⟩
  F := (25909465 / 16777216)
  G := (11790529 / 16777216)
  gamma := (12348245 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P110

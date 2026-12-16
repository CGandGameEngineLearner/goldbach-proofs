module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P121

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 121) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16859766) 24) (Dyadic.ofIntWithPrec (-16565960) 24)), (.Icc (Dyadic.ofIntWithPrec (-1592501) 24) (Dyadic.ofIntWithPrec (-1352616) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21521534 24) (Dyadic.ofIntWithPrec 22022787 24)), (.Icc (Dyadic.ofIntWithPrec 787401 24) (Dyadic.ofIntWithPrec 1265758 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9443358 24) (Dyadic.ofIntWithPrec 9758106 24)), (.Icc (Dyadic.ofIntWithPrec 13109 24) (Dyadic.ofIntWithPrec 362970 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21824307) 24) (Dyadic.ofIntWithPrec (-21729348) 24)), (.Icc (Dyadic.ofIntWithPrec (-959747) 24) (Dyadic.ofIntWithPrec (-816087) 24))⟩
  F := (21845399 / 16777216)
  G := (9668611 / 16777216)
  gamma := (3318165 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P121

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P111

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 111) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16533750) 24) (Dyadic.ofIntWithPrec (-16199835) 24)), (.Icc (Dyadic.ofIntWithPrec (-3823736) 24) (Dyadic.ofIntWithPrec (-3560428) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20431855 24) (Dyadic.ofIntWithPrec 21004468 24)), (.Icc (Dyadic.ofIntWithPrec 2452629 24) (Dyadic.ofIntWithPrec 2968289 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9007122 24) (Dyadic.ofIntWithPrec 9373527 24)), (.Icc (Dyadic.ofIntWithPrec 193229 24) (Dyadic.ofIntWithPrec 566712 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20855758) 24) (Dyadic.ofIntWithPrec (-20753775) 24)), (.Icc (Dyadic.ofIntWithPrec (-1980439) 24) (Dyadic.ofIntWithPrec (-1848612) 24))⟩
  F := (20949577 / 16777216)
  G := (4636949 / 8388608)
  gamma := (421451 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P111

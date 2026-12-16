module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P102

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 102) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15994474) 24) (Dyadic.ofIntWithPrec (-15636057) 24)), (.Icc (Dyadic.ofIntWithPrec (-5745658) 24) (Dyadic.ofIntWithPrec (-5460356) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19317472 24) (Dyadic.ofIntWithPrec 19924847 24)), (.Icc (Dyadic.ofIntWithPrec 3983770 24) (Dyadic.ofIntWithPrec 4525901 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8713224 24) (Dyadic.ofIntWithPrec 9110580 24)), (.Icc (Dyadic.ofIntWithPrec 283423 24) (Dyadic.ofIntWithPrec 676151 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19965345) 24) (Dyadic.ofIntWithPrec (-19861149) 24)), (.Icc (Dyadic.ofIntWithPrec (-2601676) 24) (Dyadic.ofIntWithPrec (-2480290) 24))⟩
  F := (20134143 / 16777216)
  G := (4502871 / 8388608)
  gamma := (13653121 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P102

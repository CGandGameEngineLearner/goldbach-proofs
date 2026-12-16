module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P120

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 120) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16840710) 24) (Dyadic.ofIntWithPrec (-16542370) 24)), (.Icc (Dyadic.ofIntWithPrec (-1818737) 24) (Dyadic.ofIntWithPrec (-1576667) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 21419349 24) (Dyadic.ofIntWithPrec 21929277 24)), (.Icc (Dyadic.ofIntWithPrec 949605 24) (Dyadic.ofIntWithPrec 1431816 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9393506 24) (Dyadic.ofIntWithPrec 9714220 24)), (.Icc (Dyadic.ofIntWithPrec 35948 24) (Dyadic.ofIntWithPrec 388098 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21730029) 24) (Dyadic.ofIntWithPrec (-21634127) 24)), (.Icc (Dyadic.ofIntWithPrec (-1079417) 24) (Dyadic.ofIntWithPrec (-936943) 24))⟩
  F := (10878411 / 8388608)
  G := (9623407 / 16777216)
  gamma := (103871 / 131072)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P120

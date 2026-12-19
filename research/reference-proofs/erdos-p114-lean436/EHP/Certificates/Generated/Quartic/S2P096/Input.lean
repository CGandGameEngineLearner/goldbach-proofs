module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P096

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 96) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15515722) 24) (Dyadic.ofIntWithPrec (-15147764) 24)), (.Icc (Dyadic.ofIntWithPrec (-6965668) 24) (Dyadic.ofIntWithPrec (-6666819) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18503863 24) (Dyadic.ofIntWithPrec 19119570 24)), (.Icc (Dyadic.ofIntWithPrec 4992802 24) (Dyadic.ofIntWithPrec 5546033 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8557550 24) (Dyadic.ofIntWithPrec 8967380 24)), (.Icc (Dyadic.ofIntWithPrec 317153 24) (Dyadic.ofIntWithPrec 719417 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19379481) 24) (Dyadic.ofIntWithPrec (-19275645) 24)), (.Icc (Dyadic.ofIntWithPrec (-2883655) 24) (Dyadic.ofIntWithPrec (-2768987) 24))⟩
  F := (19592849 / 16777216)
  G := (8860429 / 16777216)
  gamma := (13752115 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P096

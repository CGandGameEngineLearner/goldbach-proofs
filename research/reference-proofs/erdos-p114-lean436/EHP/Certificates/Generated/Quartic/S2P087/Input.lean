module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P087

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 87) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14635229) 24) (Dyadic.ofIntWithPrec (-14263121) 24)), (.Icc (Dyadic.ofIntWithPrec (-8687130) 24) (Dyadic.ofIntWithPrec (-8371873) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 17181181 24) (Dyadic.ofIntWithPrec 17789417 24)), (.Icc (Dyadic.ofIntWithPrec 6458992 24) (Dyadic.ofIntWithPrec 7016524 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8371921 24) (Dyadic.ofIntWithPrec 8788699 24)), (.Icc (Dyadic.ofIntWithPrec 339802 24) (Dyadic.ofIntWithPrec 748964 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18530415) 24) (Dyadic.ofIntWithPrec (-18429448) 24)), (.Icc (Dyadic.ofIntWithPrec (-3137987) 24) (Dyadic.ofIntWithPrec (-3032878) 24))⟩
  F := (9397117 / 8388608)
  G := (8680369 / 16777216)
  gamma := (3471075 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P087

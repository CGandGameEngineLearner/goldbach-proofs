module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P127

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 127) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16909323) 24) (Dyadic.ofIntWithPrec (-16644630) 24)), (.Icc (Dyadic.ofIntWithPrec (-227920) 24) (Dyadic.ofIntWithPrec 2 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 22105480 24) (Dyadic.ofIntWithPrec 22547811 24)), (.Icc (Dyadic.ofIntWithPrec (-151947) 24) (Dyadic.ofIntWithPrec 303892 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9776110 24) (Dyadic.ofIntWithPrec 10052197 24)), (.Icc (Dyadic.ofIntWithPrec (-151947) 24) (Dyadic.ofIntWithPrec 186115 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-22369624) 24) (Dyadic.ofIntWithPrec (-22281563) 24)), (.Icc (Dyadic.ofIntWithPrec (-150760) 24) (Dyadic.ofIntWithPrec 2 24))⟩
  F := (5592533 / 4194304)
  G := (2493193 / 4194304)
  gamma := (3282145 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P127

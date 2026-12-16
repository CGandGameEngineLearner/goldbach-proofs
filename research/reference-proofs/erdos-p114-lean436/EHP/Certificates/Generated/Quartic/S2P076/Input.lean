module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P076

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 76) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13324288) 24) (Dyadic.ofIntWithPrec (-12962131) 24)), (.Icc (Dyadic.ofIntWithPrec (-10592991) 24) (Dyadic.ofIntWithPrec (-10267484) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15408574 24) (Dyadic.ofIntWithPrec 15980820 24)), (.Icc (Dyadic.ofIntWithPrec 8135667 24) (Dyadic.ofIntWithPrec 8676600 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8206689 24) (Dyadic.ofIntWithPrec 8614142 24)), (.Icc (Dyadic.ofIntWithPrec 336164 24) (Dyadic.ofIntWithPrec 739205 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17563951) 24) (Dyadic.ofIntWithPrec (-17469641) 24)), (.Icc (Dyadic.ofIntWithPrec (-3217844) 24) (Dyadic.ofIntWithPrec (-3123368) 24))⟩
  F := (4464071 / 4194304)
  G := (4253563 / 8388608)
  gamma := (14022191 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P076

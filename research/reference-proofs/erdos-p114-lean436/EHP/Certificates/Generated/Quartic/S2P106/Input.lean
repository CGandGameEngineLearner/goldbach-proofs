module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P106

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 106) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16261626) 24) (Dyadic.ofIntWithPrec (-15912621) 24)), (.Icc (Dyadic.ofIntWithPrec (-4903866) 24) (Dyadic.ofIntWithPrec (-4628235) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19828578 24) (Dyadic.ofIntWithPrec 20423902 24)), (.Icc (Dyadic.ofIntWithPrec 3303680 24) (Dyadic.ofIntWithPrec 3835291 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8833993 24) (Dyadic.ofIntWithPrec 9219423 24)), (.Icc (Dyadic.ofIntWithPrec 250070 24) (Dyadic.ofIntWithPrec 634796 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20360701) 24) (Dyadic.ofIntWithPrec (-20257053) 24)), (.Icc (Dyadic.ofIntWithPrec (-2356955) 24) (Dyadic.ofIntWithPrec (-2230970) 24))⟩
  F := (20496667 / 16777216)
  G := (9116563 / 16777216)
  gamma := (424433 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P106

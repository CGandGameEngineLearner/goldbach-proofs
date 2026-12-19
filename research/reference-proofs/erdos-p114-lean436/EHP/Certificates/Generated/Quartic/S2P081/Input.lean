module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P081

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 81) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13949855) 24) (Dyadic.ofIntWithPrec (-13581304) 24)), (.Icc (Dyadic.ofIntWithPrec (-9755077) 24) (Dyadic.ofIntWithPrec (-9432657) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16234621 24) (Dyadic.ofIntWithPrec 16826389 24)), (.Icc (Dyadic.ofIntWithPrec 7391755 24) (Dyadic.ofIntWithPrec 7943234 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8274464 24) (Dyadic.ofIntWithPrec 8688463 24)), (.Icc (Dyadic.ofIntWithPrec 341211 24) (Dyadic.ofIntWithPrec 749117 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17992070) 24) (Dyadic.ofIntWithPrec (-17894351) 24)), (.Icc (Dyadic.ofIntWithPrec (-3209946) 24) (Dyadic.ofIntWithPrec (-3110792) 24))⟩
  F := (2284521 / 2097152)
  G := (8580423 / 16777216)
  gamma := (13962535 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P081

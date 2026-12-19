module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P101

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 101) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15921058) 24) (Dyadic.ofIntWithPrec (-15560668) 24)), (.Icc (Dyadic.ofIntWithPrec (-5952688) 24) (Dyadic.ofIntWithPrec (-5665030) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19185759 24) (Dyadic.ofIntWithPrec 19795319 24)), (.Icc (Dyadic.ofIntWithPrec 4153114 24) (Dyadic.ofIntWithPrec 4697509 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8685258 24) (Dyadic.ofIntWithPrec 9085141 24)), (.Icc (Dyadic.ofIntWithPrec 290305 24) (Dyadic.ofIntWithPrec 684849 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19866953) 24) (Dyadic.ofIntWithPrec (-19762721) 24)), (.Icc (Dyadic.ofIntWithPrec (-2655526) 24) (Dyadic.ofIntWithPrec (-2535275) 24))⟩
  F := (20043643 / 16777216)
  G := (8979883 / 16777216)
  gamma := (13670263 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P101

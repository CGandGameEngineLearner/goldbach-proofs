module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P104

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 104) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16133411) 24) (Dyadic.ofIntWithPrec (-15779399) 24)), (.Icc (Dyadic.ofIntWithPrec (-5327425) 24) (Dyadic.ofIntWithPrec (-5046917) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19576182 24) (Dyadic.ofIntWithPrec 20178200 24)), (.Icc (Dyadic.ofIntWithPrec 3644139 24) (Dyadic.ofIntWithPrec 4181291 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8771774 24) (Dyadic.ofIntWithPrec 9163531 24)), (.Icc (Dyadic.ofIntWithPrec 267962 24) (Dyadic.ofIntWithPrec 656826 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20162745) 24) (Dyadic.ofIntWithPrec (-20058739) 24)), (.Icc (Dyadic.ofIntWithPrec (-2485299) 24) (Dyadic.ofIntWithPrec (-2361624) 24))⟩
  F := (10157669 / 8388608)
  G := (9059621 / 16777216)
  gamma := (13618035 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P104

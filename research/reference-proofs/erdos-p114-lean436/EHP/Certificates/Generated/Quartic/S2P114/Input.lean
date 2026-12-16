module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P114

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 114) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16662756) 24) (Dyadic.ofIntWithPrec (-16339572) 24)), (.Icc (Dyadic.ofIntWithPrec (-3162857) 24) (Dyadic.ofIntWithPrec (-2906862) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20774892 24) (Dyadic.ofIntWithPrec 21329723 24)), (.Icc (Dyadic.ofIntWithPrec 1945254 24) (Dyadic.ofIntWithPrec 2450222 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9124346 24) (Dyadic.ofIntWithPrec 9477142 24)), (.Icc (Dyadic.ofIntWithPrec 149549 24) (Dyadic.ofIntWithPrec 515919 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21150955) 24) (Dyadic.ofIntWithPrec (-21050537) 24)), (.Icc (Dyadic.ofIntWithPrec (-1713710) 24) (Dyadic.ofIntWithPrec (-1578345) 24))⟩
  F := (10610133 / 8388608)
  G := (9379945 / 16777216)
  gamma := (13425613 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P114

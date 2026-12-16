module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P068To072

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 68 72) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17242093) 24) (Dyadic.ofIntWithPrec (-16324873) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 34102467 24) (Dyadic.ofIntWithPrec 37073479 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11920463 24) (Dyadic.ofIntWithPrec 13810356 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-36073919) 24) (Dyadic.ofIntWithPrec (-35047401) 24)), (.singleton 0)⟩
  F := (36073919 / 16777216)
  G := (13438007 / 16777216)
  gamma := (2811461 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P068To072

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P016To024

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 16 24) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-4686577) 24) (Dyadic.ofIntWithPrec (-2990934) 24)), (.Icc (Dyadic.ofIntWithPrec (-16887525) 24) (Dyadic.ofIntWithPrec (-15779682) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 3418607 24) (Dyadic.ofIntWithPrec 5488305 24)), (.Icc (Dyadic.ofIntWithPrec 13065021 24) (Dyadic.ofIntWithPrec 14472854 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7474606 24) (Dyadic.ofIntWithPrec 8627291 24)), (.Icc (Dyadic.ofIntWithPrec (-706721) 24) (Dyadic.ofIntWithPrec 1065623 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14541618) 24) (Dyadic.ofIntWithPrec (-14311764) 24)), (.Icc (Dyadic.ofIntWithPrec (-1416910) 24) (Dyadic.ofIntWithPrec (-922016) 24))⟩
  F := (14610485 / 16777216)
  G := (8261525 / 16777216)
  gamma := (14347359 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P016To024

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P048To050

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 48 50) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-9316946) 24) (Dyadic.ofIntWithPrec (-8735210) 24)), (.Icc (Dyadic.ofIntWithPrec (-14432724) 24) (Dyadic.ofIntWithPrec (-13862430) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 10140932 24) (Dyadic.ofIntWithPrec 10965268 24)), (.Icc (Dyadic.ofIntWithPrec 11352108 24) (Dyadic.ofIntWithPrec 12163396 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7837912 24) (Dyadic.ofIntWithPrec 8473740 24)), (.Icc (Dyadic.ofIntWithPrec 78776 24) (Dyadic.ofIntWithPrec 734798 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15649968) 24) (Dyadic.ofIntWithPrec (-15515937) 24)), (.Icc (Dyadic.ofIntWithPrec (-2643771) 24) (Dyadic.ofIntWithPrec (-2496070) 24))⟩
  F := (15871705 / 16777216)
  G := (2071477 / 4194304)
  gamma := (7125711 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P048To050

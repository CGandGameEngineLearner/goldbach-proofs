module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P097

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 97) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15601787) 24) (Dyadic.ofIntWithPrec (-15235037) 24)), (.Icc (Dyadic.ofIntWithPrec (-6766129) 24) (Dyadic.ofIntWithPrec (-6469427) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18643329 24) (Dyadic.ofIntWithPrec 19258429 24)), (.Icc (Dyadic.ofIntWithPrec 4825984 24) (Dyadic.ofIntWithPrec 5377794 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8581552 24) (Dyadic.ofIntWithPrec 8989748 24)), (.Icc (Dyadic.ofIntWithPrec 312721 24) (Dyadic.ofIntWithPrec 713637 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19476266) 24) (Dyadic.ofIntWithPrec (-19372277) 24)), (.Icc (Dyadic.ofIntWithPrec (-2843329) 24) (Dyadic.ofIntWithPrec (-2727559) 24))⟩
  F := (19682719 / 16777216)
  G := (4441541 / 8388608)
  gamma := (1717031 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P097

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P040To044

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 40 44) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-8376648) 24) (Dyadic.ofIntWithPrec (-7300299) 24)), (.Icc (Dyadic.ofIntWithPrec (-15365805) 24) (Dyadic.ofIntWithPrec (-14331353) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 8402036 24) (Dyadic.ofIntWithPrec 9876152 24)), (.Icc (Dyadic.ofIntWithPrec 11687989 24) (Dyadic.ofIntWithPrec 13110358 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7562951 24) (Dyadic.ofIntWithPrec 8691538 24)), (.Icc (Dyadic.ofIntWithPrec (-243289) 24) (Dyadic.ofIntWithPrec 959060 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15333333) 24) (Dyadic.ofIntWithPrec (-15099759) 24)), (.Icc (Dyadic.ofIntWithPrec (-2424374) 24) (Dyadic.ofIntWithPrec (-2144246) 24))⟩
  F := (7761905 / 8388608)
  G := (2085099 / 4194304)
  gamma := (14261669 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P040To044

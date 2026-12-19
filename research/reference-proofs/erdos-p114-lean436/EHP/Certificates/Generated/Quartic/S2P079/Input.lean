module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P079

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 79) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13705320) 24) (Dyadic.ofIntWithPrec (-13338976) 24)), (.Icc (Dyadic.ofIntWithPrec (-10096044) 24) (Dyadic.ofIntWithPrec (-9772053) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15908156 24) (Dyadic.ofIntWithPrec 16492693 24)), (.Icc (Dyadic.ofIntWithPrec 7693191 24) (Dyadic.ofIntWithPrec 8241045 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8245988 24) (Dyadic.ofIntWithPrec 8657815 24)), (.Icc (Dyadic.ofIntWithPrec 339795 24) (Dyadic.ofIntWithPrec 746173 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17818453) 24) (Dyadic.ofIntWithPrec (-17722026) 24)), (.Icc (Dyadic.ofIntWithPrec (-3218482) 24) (Dyadic.ofIntWithPrec (-3121231) 24))⟩
  F := (18106791 / 16777216)
  G := (4275049 / 8388608)
  gamma := (6993491 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P079

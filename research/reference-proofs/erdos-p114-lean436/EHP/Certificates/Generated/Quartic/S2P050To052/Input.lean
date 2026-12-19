module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P050To052

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 50 52) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-9655951) 24) (Dyadic.ofIntWithPrec (-9061676) 24)), (.Icc (Dyadic.ofIntWithPrec (-14221627) 24) (Dyadic.ofIntWithPrec (-13638506) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 10529299 24) (Dyadic.ofIntWithPrec 11379246 24)), (.Icc (Dyadic.ofIntWithPrec 11139872 24) (Dyadic.ofIntWithPrec 11978053 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7841743 24) (Dyadic.ofIntWithPrec 8496280 24)), (.Icc (Dyadic.ofIntWithPrec 84504 24) (Dyadic.ofIntWithPrec 755636 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15767169) 24) (Dyadic.ofIntWithPrec (-15628409) 24)), (.Icc (Dyadic.ofIntWithPrec (-2718755) 24) (Dyadic.ofIntWithPrec (-2568659) 24))⟩
  F := (15999851 / 16777216)
  G := (4151583 / 8388608)
  gamma := (3559179 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P050To052

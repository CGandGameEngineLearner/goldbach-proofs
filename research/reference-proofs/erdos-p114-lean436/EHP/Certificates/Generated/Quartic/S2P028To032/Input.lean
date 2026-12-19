module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P028To032

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 28 32) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-6156451) 24) (Dyadic.ofIntWithPrec (-5218312) 24)), (.Icc (Dyadic.ofIntWithPrec (-16188054) 24) (Dyadic.ofIntWithPrec (-15391645) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 5998148 24) (Dyadic.ofIntWithPrec 7203969 24)), (.Icc (Dyadic.ofIntWithPrec 12745613 24) (Dyadic.ofIntWithPrec 13787936 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7648488 24) (Dyadic.ofIntWithPrec 8491547 24)), (.Icc (Dyadic.ofIntWithPrec (-244543) 24) (Dyadic.ofIntWithPrec 771200 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14798629) 24) (Dyadic.ofIntWithPrec (-14628205) 24)), (.Icc (Dyadic.ofIntWithPrec (-1838119) 24) (Dyadic.ofIntWithPrec (-1578625) 24))⟩
  F := (14912347 / 16777216)
  G := (8230517 / 16777216)
  gamma := (7168251 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P028To032

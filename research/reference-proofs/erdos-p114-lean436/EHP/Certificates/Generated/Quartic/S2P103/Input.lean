module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P103

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 103) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16065268) 24) (Dyadic.ofIntWithPrec (-15708978) 24)), (.Icc (Dyadic.ofIntWithPrec (-5537225) 24) (Dyadic.ofIntWithPrec (-5254308) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 19447614 24) (Dyadic.ofIntWithPrec 20052477 24)), (.Icc (Dyadic.ofIntWithPrec 3814090 24) (Dyadic.ofIntWithPrec 4353806 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8742054 24) (Dyadic.ofIntWithPrec 9136701 24)), (.Icc (Dyadic.ofIntWithPrec 275983 24) (Dyadic.ofIntWithPrec 666817 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-20063955) 24) (Dyadic.ofIntWithPrec (-19959834) 24)), (.Icc (Dyadic.ofIntWithPrec (-2544954) 24) (Dyadic.ofIntWithPrec (-2422425) 24))⟩
  F := (20224715 / 16777216)
  G := (1129039 / 2097152)
  gamma := (13635713 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P103

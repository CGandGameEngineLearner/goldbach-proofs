module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P099

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 99) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-15766483) 24) (Dyadic.ofIntWithPrec (-15402606) 24)), (.Icc (Dyadic.ofIntWithPrec (-6362407) 24) (Dyadic.ofIntWithPrec (-6070143) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 18917646 24) (Dyadic.ofIntWithPrec 19530608 24)), (.Icc (Dyadic.ofIntWithPrec 4490563 24) (Dyadic.ofIntWithPrec 5039002 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8631821 24) (Dyadic.ofIntWithPrec 9036218 24)), (.Icc (Dyadic.ofIntWithPrec 302492 24) (Dyadic.ofIntWithPrec 700410 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-19670964) 24) (Dyadic.ofIntWithPrec (-19566779) 24)), (.Icc (Dyadic.ofIntWithPrec (-2754835) 24) (Dyadic.ofIntWithPrec (-2636838) 24))⟩
  F := (19862929 / 16777216)
  G := (4465101 / 8388608)
  gamma := (6851883 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P099

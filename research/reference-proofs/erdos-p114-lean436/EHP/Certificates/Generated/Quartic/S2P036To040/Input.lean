module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P036To040

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 36 40) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-7647562) 24) (Dyadic.ofIntWithPrec (-6619769) 24)), (.Icc (Dyadic.ofIntWithPrec (-15678096) 24) (Dyadic.ofIntWithPrec (-14715673) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 7613747 24) (Dyadic.ofIntWithPrec 8992577 24)), (.Icc (Dyadic.ofIntWithPrec 12069715 24) (Dyadic.ofIntWithPrec 13369602 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7586561 24) (Dyadic.ofIntWithPrec 8624965 24)), (.Icc (Dyadic.ofIntWithPrec (-241719) 24) (Dyadic.ofIntWithPrec 896692 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15137312) 24) (Dyadic.ofIntWithPrec (-14924281) 24)), (.Icc (Dyadic.ofIntWithPrec (-2239234) 24) (Dyadic.ofIntWithPrec (-1966755) 24))⟩
  F := (7651019 / 8388608)
  G := (8302337 / 16777216)
  gamma := (14288455 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P036To040

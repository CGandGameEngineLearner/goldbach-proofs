module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P044To046

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 44 46) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-8626504) 24) (Dyadic.ofIntWithPrec (-8069886) 24)), (.Icc (Dyadic.ofIntWithPrec (-14827867) 24) (Dyadic.ofIntWithPrec (-14286429) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 9353700 24) (Dyadic.ofIntWithPrec 10127426 24)), (.Icc (Dyadic.ofIntWithPrec 11755330 24) (Dyadic.ofIntWithPrec 12510341 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7833617 24) (Dyadic.ofIntWithPrec 8429582 24)), (.Icc (Dyadic.ofIntWithPrec 66563 24) (Dyadic.ofIntWithPrec 691390 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15428401) 24) (Dyadic.ofIntWithPrec (-15304095) 24)), (.Icc (Dyadic.ofIntWithPrec (-2482954) 24) (Dyadic.ofIntWithPrec (-2339752) 24))⟩
  F := (1953365 / 2097152)
  G := (8253075 / 16777216)
  gamma := (446225 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P044To046

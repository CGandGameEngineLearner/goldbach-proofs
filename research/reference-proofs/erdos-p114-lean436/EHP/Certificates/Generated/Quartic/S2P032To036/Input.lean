module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P032To036

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 32 36) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-6906885) 24) (Dyadic.ofIntWithPrec (-5925429) 24)), (.Icc (Dyadic.ofIntWithPrec (-15952127) 24) (Dyadic.ofIntWithPrec (-15069237) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 6812273 24) (Dyadic.ofIntWithPrec 8101248 24)), (.Icc (Dyadic.ofIntWithPrec 12422481 24) (Dyadic.ofIntWithPrec 13595440 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7615197 24) (Dyadic.ofIntWithPrec 8558248 24)), (.Icc (Dyadic.ofIntWithPrec (-241948) 24) (Dyadic.ofIntWithPrec 833776 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14958998) 24) (Dyadic.ofIntWithPrec (-14767040) 24)), (.Icc (Dyadic.ofIntWithPrec (-2043387) 24) (Dyadic.ofIntWithPrec (-1777786) 24))⟩
  F := (3774479 / 4194304)
  G := (8265721 / 16777216)
  gamma := (14313395 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P032To036

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P066To068

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 66 68) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-12188962) 24) (Dyadic.ofIntWithPrec (-11503033) 24)), (.Icc (Dyadic.ofIntWithPrec (-12212956) 24) (Dyadic.ofIntWithPrec (-11566773) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 13497575 24) (Dyadic.ofIntWithPrec 14545821 24)), (.Icc (Dyadic.ofIntWithPrec 9201538 24) (Dyadic.ofIntWithPrec 10217353 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7918884 24) (Dyadic.ofIntWithPrec 8690052 24)), (.Icc (Dyadic.ofIntWithPrec 122607 24) (Dyadic.ofIntWithPrec 892177 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16852172) 24) (Dyadic.ofIntWithPrec (-16679516) 24)), (.Icc (Dyadic.ofIntWithPrec (-3162867) 24) (Dyadic.ofIntWithPrec (-2990171) 24))⟩
  F := (4286603 / 4194304)
  G := (4232365 / 8388608)
  gamma := (7049159 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P066To068

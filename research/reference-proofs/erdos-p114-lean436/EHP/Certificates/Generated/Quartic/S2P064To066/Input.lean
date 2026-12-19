module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P064To066

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 64 66) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-11891915) 24) (Dyadic.ofIntWithPrec (-11216016) 24)), (.Icc (Dyadic.ofIntWithPrec (-12494691) 24) (Dyadic.ofIntWithPrec (-11852547) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 13140900 24) (Dyadic.ofIntWithPrec 14166036 24)), (.Icc (Dyadic.ofIntWithPrec 9466030 24) (Dyadic.ofIntWithPrec 10463823 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7904472 24) (Dyadic.ofIntWithPrec 8664286 24)), (.Icc (Dyadic.ofIntWithPrec 118710 24) (Dyadic.ofIntWithPrec 878595 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16702772) 24) (Dyadic.ofIntWithPrec (-16533916) 24)), (.Icc (Dyadic.ofIntWithPrec (-3124429) 24) (Dyadic.ofIntWithPrec (-2954890) 24))⟩
  F := (2124061 / 2097152)
  G := (1055245 / 2097152)
  gamma := (14117729 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P064To066

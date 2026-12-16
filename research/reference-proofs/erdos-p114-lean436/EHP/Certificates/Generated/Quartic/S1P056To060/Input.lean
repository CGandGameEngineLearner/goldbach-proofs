module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P056To060

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 56 60) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17178605) 24) (Dyadic.ofIntWithPrec (-16385206) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 37247111 24) (Dyadic.ofIntWithPrec 40109749 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11622235 24) (Dyadic.ofIntWithPrec 13418730 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-39172565) 24) (Dyadic.ofIntWithPrec (-38138230) 24)), (.singleton 0)⟩
  F := (39172565 / 16777216)
  G := (13105195 / 16777216)
  gamma := (11038441 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P056To060

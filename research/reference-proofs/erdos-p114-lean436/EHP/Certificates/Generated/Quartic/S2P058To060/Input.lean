module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P058To060

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 58 60) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-10965318) 24) (Dyadic.ofIntWithPrec (-10322460) 24)), (.Icc (Dyadic.ofIntWithPrec (-13287791) 24) (Dyadic.ofIntWithPrec (-12664314) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 12045512 24) (Dyadic.ofIntWithPrec 12997536 24)), (.Icc (Dyadic.ofIntWithPrec 10222525 24) (Dyadic.ofIntWithPrec 11158630 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7869370 24) (Dyadic.ofIntWithPrec 8589870 24)), (.Icc (Dyadic.ofIntWithPrec 105243 24) (Dyadic.ofIntWithPrec 831532 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16277669) 24) (Dyadic.ofIntWithPrec (-16121011) 24)), (.Icc (Dyadic.ofIntWithPrec (-2978126) 24) (Dyadic.ofIntWithPrec (-2817492) 24))⟩
  F := (8273931 / 8388608)
  G := (8378339 / 16777216)
  gamma := (442883 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P058To060

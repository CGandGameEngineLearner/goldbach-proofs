module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P094To096

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 94 96) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17098880) 24) (Dyadic.ofIntWithPrec (-16461603) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 28543335 24) (Dyadic.ofIntWithPrec 30134147 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12066894 24) (Dyadic.ofIntWithPrec 13100943 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-29567269) 24) (Dyadic.ofIntWithPrec (-29090582) 24)), (.singleton 0)⟩
  F := (29567269 / 16777216)
  G := (12854491 / 16777216)
  gamma := (11839093 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P094To096

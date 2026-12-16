module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P032To040

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 32 40) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17405566) 24) (Dyadic.ofIntWithPrec (-16171550) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 41724342 24) (Dyadic.ofIntWithPrec 47006889 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9667836 24) (Dyadic.ofIntWithPrec 12903548 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-45309922) 24) (Dyadic.ofIntWithPrec (-43287020) 24)), (.singleton 0)⟩
  F := (22654961 / 8388608)
  G := (12437725 / 16777216)
  gamma := (10709263 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P032To040

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P072To074

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 72 74) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13041245) 24) (Dyadic.ofIntWithPrec (-12329032) 24)), (.Icc (Dyadic.ofIntWithPrec (-11316653) 24) (Dyadic.ofIntWithPrec (-10664699) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 14540961 24) (Dyadic.ofIntWithPrec 15653115 24)), (.Icc (Dyadic.ofIntWithPrec 8373244 24) (Dyadic.ofIntWithPrec 9434790 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7970997 24) (Dyadic.ofIntWithPrec 8772581 24)), (.Icc (Dyadic.ofIntWithPrec 131385 24) (Dyadic.ofIntWithPrec 926702 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17322375) 24) (Dyadic.ofIntWithPrec (-17139213) 24)), (.Icc (Dyadic.ofIntWithPrec (-3243930) 24) (Dyadic.ofIntWithPrec (-3061209) 24))⟩
  F := (4405875 / 4194304)
  G := (8540079 / 16777216)
  gamma := (438631 / 524288)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P072To074

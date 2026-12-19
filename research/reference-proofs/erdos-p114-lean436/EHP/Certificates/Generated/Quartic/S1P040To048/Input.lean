module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P040To048

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 40 48) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17465992) 24) (Dyadic.ofIntWithPrec (-16115602) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 39611207 24) (Dyadic.ofIntWithPrec 45064135 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10148717 24) (Dyadic.ofIntWithPrec 13517093 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-43287025) 24) (Dyadic.ofIntWithPrec (-41237410) 24)), (.singleton 0)⟩
  F := (43287025 / 16777216)
  G := (12984045 / 16777216)
  gamma := (2702039 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P040To048

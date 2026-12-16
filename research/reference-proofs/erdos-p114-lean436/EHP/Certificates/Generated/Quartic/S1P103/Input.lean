module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P103

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 103) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16958165) 24) (Dyadic.ofIntWithPrec (-16598198) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 26945384 24) (Dyadic.ofIntWithPrec 27759013 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11885169 24) (Dyadic.ofIntWithPrec 12414747 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-27462820) 24) (Dyadic.ofIntWithPrec (-27235997) 24)), (.singleton 0)⟩
  F := (6865705 / 4194304)
  G := (1535285 / 2097152)
  gamma := (756759 / 1048576)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P103

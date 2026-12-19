module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P101

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 101) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16952931) 24) (Dyadic.ofIntWithPrec (-16603322) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 27404137 24) (Dyadic.ofIntWithPrec 28213386 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12003575 24) (Dyadic.ofIntWithPrec 12530390 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-27920961) 24) (Dyadic.ofIntWithPrec (-27691149) 24)), (.singleton 0)⟩
  F := (27920961 / 16777216)
  G := (3100129 / 4194304)
  gamma := (3011193 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P101

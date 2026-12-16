module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P122

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterCell 122) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17019457) 24) (Dyadic.ofIntWithPrec (-16538422) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 22945253 24) (Dyadic.ofIntWithPrec 23804401 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 10283764 24) (Dyadic.ofIntWithPrec 10828897 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-23465591) 24) (Dyadic.ofIntWithPrec (-23276549) 24)), (.singleton 0)⟩
  F := (23465591 / 16777216)
  G := (10674769 / 16777216)
  gamma := (3209611 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P122

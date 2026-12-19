module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P115

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 115) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-16699899) 24) (Dyadic.ofIntWithPrec (-16380553) 24)), (.Icc (Dyadic.ofIntWithPrec (-2940723) 24) (Dyadic.ofIntWithPrec (-2687128) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 20886116 24) (Dyadic.ofIntWithPrec 21434325 24)), (.Icc (Dyadic.ofIntWithPrec 1777204 24) (Dyadic.ofIntWithPrec 2278474 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9165859 24) (Dyadic.ofIntWithPrec 9513755 24)), (.Icc (Dyadic.ofIntWithPrec 133181 24) (Dyadic.ofIntWithPrec 497158 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-21248723) 24) (Dyadic.ofIntWithPrec (-21148926) 24)), (.Icc (Dyadic.ofIntWithPrec (-1617578) 24) (Dyadic.ofIntWithPrec (-1481029) 24))⟩
  F := (21310203 / 16777216)
  G := (2354367 / 4194304)
  gamma := (13404723 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P115

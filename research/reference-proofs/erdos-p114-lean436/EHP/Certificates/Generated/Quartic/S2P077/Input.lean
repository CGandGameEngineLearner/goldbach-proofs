module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P077

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 77) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13453156) 24) (Dyadic.ofIntWithPrec (-13089490) 24)), (.Icc (Dyadic.ofIntWithPrec (-10429294) 24) (Dyadic.ofIntWithPrec (-10104177) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15576401 24) (Dyadic.ofIntWithPrec 16152926 24)), (.Icc (Dyadic.ofIntWithPrec 7989500 24) (Dyadic.ofIntWithPrec 8532937 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8219349 24) (Dyadic.ofIntWithPrec 8628406 24)), (.Icc (Dyadic.ofIntWithPrec 337564 24) (Dyadic.ofIntWithPrec 741856 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17647976) 24) (Dyadic.ofIntWithPrec (-17552936) 24)), (.Icc (Dyadic.ofIntWithPrec (-3219801) 24) (Dyadic.ofIntWithPrec (-3124410) 24))⟩
  F := (8969645 / 8388608)
  G := (8521127 / 16777216)
  gamma := (7005323 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P077

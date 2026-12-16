module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P074

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 74) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13061134) 24) (Dyadic.ofIntWithPrec (-12702316) 24)), (.Icc (Dyadic.ofIntWithPrec (-10914461) 24) (Dyadic.ofIntWithPrec (-10588532) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 15069092 24) (Dyadic.ofIntWithPrec 15632269 24)), (.Icc (Dyadic.ofIntWithPrec 8423899 24) (Dyadic.ofIntWithPrec 8959247 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8182638 24) (Dyadic.ofIntWithPrec 8586450 24)), (.Icc (Dyadic.ofIntWithPrec 332833 24) (Dyadic.ofIntWithPrec 732957 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17398402) 24) (Dyadic.ofIntWithPrec (-17305616) 24)), (.Icc (Dyadic.ofIntWithPrec (-3208876) 24) (Dyadic.ofIntWithPrec (-3116195) 24))⟩
  F := (8845921 / 8388608)
  G := (8480051 / 16777216)
  gamma := (3511179 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P074

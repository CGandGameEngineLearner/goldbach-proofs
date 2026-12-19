module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P084To086

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 84 86) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17057435) 24) (Dyadic.ofIntWithPrec (-16501601) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 30998810 24) (Dyadic.ofIntWithPrec 32547721 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12363132 24) (Dyadic.ofIntWithPrec 13363354 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-32013033) 24) (Dyadic.ofIntWithPrec (-31516558) 24)), (.singleton 0)⟩
  F := (32013033 / 16777216)
  G := (13143823 / 16777216)
  gamma := (1447869 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P084To086

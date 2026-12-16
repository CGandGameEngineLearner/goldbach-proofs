module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P086To088

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 86 88) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17065102) 24) (Dyadic.ofIntWithPrec (-16494186) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 30500098 24) (Dyadic.ofIntWithPrec 32057362 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 12322770 24) (Dyadic.ofIntWithPrec 13330017 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-31516563) 24) (Dyadic.ofIntWithPrec (-31023455) 24)), (.singleton 0)⟩
  F := (31516563 / 16777216)
  G := (13105143 / 16777216)
  gamma := (11631017 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P086To088

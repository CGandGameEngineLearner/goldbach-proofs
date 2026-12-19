module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P060To064

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 60 64) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17198406) 24) (Dyadic.ofIntWithPrec (-16366341) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 36196088 24) (Dyadic.ofIntWithPrec 39095685 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11751847 24) (Dyadic.ofIntWithPrec 13579831 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-38138235) 24) (Dyadic.ofIntWithPrec (-37104781) 24)), (.singleton 0)⟩
  F := (38138235 / 16777216)
  G := (13247261 / 16777216)
  gamma := (11103879 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P060To064

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P064To068

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 64 68) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17219524) 24) (Dyadic.ofIntWithPrec (-16346269) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 35147308 24) (Dyadic.ofIntWithPrec 38082997 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 11851727 24) (Dyadic.ofIntWithPrec 13710854 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-37104786) 24) (Dyadic.ofIntWithPrec (-36073914) 24)), (.singleton 0)⟩
  F := (18552393 / 8388608)
  G := (13358673 / 16777216)
  gamma := (5586461 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P064To068

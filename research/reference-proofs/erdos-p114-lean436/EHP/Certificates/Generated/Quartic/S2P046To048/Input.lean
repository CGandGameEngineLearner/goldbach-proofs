module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P046To048

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 46 48) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-8973724) 24) (Dyadic.ofIntWithPrec (-8404560) 24)), (.Icc (Dyadic.ofIntWithPrec (-14634812) 24) (Dyadic.ofIntWithPrec (-14078418) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 9749033 24) (Dyadic.ofIntWithPrec 10547929 24)), (.Icc (Dyadic.ofIntWithPrec 11557292 24) (Dyadic.ofIntWithPrec 12340838 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7835218 24) (Dyadic.ofIntWithPrec 8451511 24)), (.Icc (Dyadic.ofIntWithPrec 72803 24) (Dyadic.ofIntWithPrec 713359 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15537032) 24) (Dyadic.ofIntWithPrec (-15407819) 24)), (.Icc (Dyadic.ofIntWithPrec (-2565110) 24) (Dyadic.ofIntWithPrec (-2419707) 24))⟩
  F := (15747353 / 16777216)
  G := (8269217 / 16777216)
  gamma := (14265581 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P046To048

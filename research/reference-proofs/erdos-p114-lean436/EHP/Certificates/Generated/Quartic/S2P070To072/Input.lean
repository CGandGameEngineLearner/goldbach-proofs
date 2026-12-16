module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P070To072

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 70 72) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-12763874) 24) (Dyadic.ofIntWithPrec (-12059728) 24)), (.Icc (Dyadic.ofIntWithPrec (-11623855) 24) (Dyadic.ofIntWithPrec (-10972788) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 14197695 24) (Dyadic.ofIntWithPrec 15289568 24)), (.Icc (Dyadic.ofIntWithPrec 8654977 24) (Dyadic.ofIntWithPrec 9702716 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7951908 24) (Dyadic.ofIntWithPrec 8744260 24)), (.Icc (Dyadic.ofIntWithPrec 128842 24) (Dyadic.ofIntWithPrec 916443 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17162060) 24) (Dyadic.ofIntWithPrec (-16982244) 24)), (.Icc (Dyadic.ofIntWithPrec (-3222862) 24) (Dyadic.ofIntWithPrec (-3043574) 24))⟩
  F := (17462049 / 16777216)
  G := (4256923 / 8388608)
  gamma := (14057563 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P070To072

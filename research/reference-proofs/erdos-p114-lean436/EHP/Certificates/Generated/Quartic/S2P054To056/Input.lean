module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P054To056

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 54 56) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-10320418) 24) (Dyadic.ofIntWithPrec (-9701414) 24)), (.Icc (Dyadic.ofIntWithPrec (-13772526) 24) (Dyadic.ofIntWithPrec (-13167020) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 11295048 24) (Dyadic.ofIntWithPrec 12196320 24)), (.Icc (Dyadic.ofIntWithPrec 10694657 24) (Dyadic.ofIntWithPrec 11583845 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7852997 24) (Dyadic.ofIntWithPrec 8542351 24)), (.Icc (Dyadic.ofIntWithPrec 95284 24) (Dyadic.ofIntWithPrec 795221 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-16014181) 24) (Dyadic.ofIntWithPrec (-15866258) 24)), (.Icc (Dyadic.ofIntWithPrec (-2856942) 24) (Dyadic.ofIntWithPrec (-2701769) 24))⟩
  F := (16267025 / 16777216)
  G := (4169737 / 8388608)
  gamma := (7102815 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P054To056

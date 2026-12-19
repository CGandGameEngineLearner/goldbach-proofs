module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P052To054

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 52 54) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-9990516) 24) (Dyadic.ofIntWithPrec (-9383799) 24)), (.Icc (Dyadic.ofIntWithPrec (-14001550) 24) (Dyadic.ofIntWithPrec (-13406688) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 10914036 24) (Dyadic.ofIntWithPrec 11789663 24)), (.Icc (Dyadic.ofIntWithPrec 10920686 24) (Dyadic.ofIntWithPrec 11784853 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7846755 24) (Dyadic.ofIntWithPrec 8519145 24)), (.Icc (Dyadic.ofIntWithPrec 90002 24) (Dyadic.ofIntWithPrec 775802 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-15888590) 24) (Dyadic.ofIntWithPrec (-15745197) 24)), (.Icc (Dyadic.ofIntWithPrec (-2789875) 24) (Dyadic.ofIntWithPrec (-2637289) 24))⟩
  F := (16131667 / 16777216)
  G := (4160507 / 8388608)
  gamma := (14221455 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P052To054

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P008To016

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 8 16) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-3111211) 24) (Dyadic.ofIntWithPrec (-1514802) 24)), (.Icc (Dyadic.ofIntWithPrec (-16945856) 24) (Dyadic.ofIntWithPrec (-16266811) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 1737618 24) (Dyadic.ofIntWithPrec 3621711 24)), (.Icc (Dyadic.ofIntWithPrec 13598025 24) (Dyadic.ofIntWithPrec 14447304 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7676918 24) (Dyadic.ofIntWithPrec 8377047 24)), (.Icc (Dyadic.ofIntWithPrec (-704690) 24) (Dyadic.ofIntWithPrec 921598 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14345471) 24) (Dyadic.ofIntWithPrec (-14206747) 24)), (.Icc (Dyadic.ofIntWithPrec (-951884) 24) (Dyadic.ofIntWithPrec (-469172) 24))⟩
  F := (14377017 / 16777216)
  G := (8158589 / 16777216)
  gamma := (7196757 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P008To016

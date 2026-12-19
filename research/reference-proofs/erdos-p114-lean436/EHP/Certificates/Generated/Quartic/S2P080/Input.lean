module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P080

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 80) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-13828557) 24) (Dyadic.ofIntWithPrec (-13461048) 24)), (.Icc (Dyadic.ofIntWithPrec (-9926518) 24) (Dyadic.ofIntWithPrec (-9603258) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16072057 24) (Dyadic.ofIntWithPrec 16660310 24)), (.Icc (Dyadic.ofIntWithPrec 7543100 24) (Dyadic.ofIntWithPrec 8092866 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8259990 24) (Dyadic.ofIntWithPrec 8672979 24)), (.Icc (Dyadic.ofIntWithPrec 340609 24) (Dyadic.ofIntWithPrec 747821 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-17904877) 24) (Dyadic.ofIntWithPrec (-17807792) 24)), (.Icc (Dyadic.ofIntWithPrec (-3215134) 24) (Dyadic.ofIntWithPrec (-3116937) 24))⟩
  F := (18191253 / 16777216)
  G := (4282543 / 8388608)
  gamma := (6987429 / 8388608)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P080

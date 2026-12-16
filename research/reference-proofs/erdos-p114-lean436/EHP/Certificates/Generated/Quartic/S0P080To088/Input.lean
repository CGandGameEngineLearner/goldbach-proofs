module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P080To088

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 80 88) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16177031 24) (Dyadic.ofIntWithPrec 17399669 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-70173609) 24) (Dyadic.ofIntWithPrec (-61794948) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-1637139) 24) (Dyadic.ofIntWithPrec 3276978 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-67663241) 24) (Dyadic.ofIntWithPrec (-64087597) 24)), (.singleton 0)⟩
  F := (67663241 / 16777216)
  G := (3159749 / 16777216)
  gamma := (2490535 / 4194304)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P080To088

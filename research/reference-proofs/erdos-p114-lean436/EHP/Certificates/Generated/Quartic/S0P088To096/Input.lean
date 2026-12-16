module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S0P088To096

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 0 (quarticParameterRange 88 96) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec 16156583 24) (Dyadic.ofIntWithPrec 17421689 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec (-70862842) 24) (Dyadic.ofIntWithPrec (-62118129) 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec (-2096200) 24) (Dyadic.ofIntWithPrec 3059167 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-68241453) 24) (Dyadic.ofIntWithPrec (-64504300) 24)), (.singleton 0)⟩
  F := (68241453 / 16777216)
  G := (2946001 / 16777216)
  gamma := (9948079 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S0P088To096

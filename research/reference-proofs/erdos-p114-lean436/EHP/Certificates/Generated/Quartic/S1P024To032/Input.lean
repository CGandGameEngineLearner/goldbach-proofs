module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S1P024To032

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 1 (quarticParameterRange 24 32) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-17351114) 24) (Dyadic.ofIntWithPrec (-16222300) 24)), (.singleton 0)⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 43811272 24) (Dyadic.ofIntWithPrec 48913161 24)), (.singleton 0)⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 9109765 24) (Dyadic.ofIntWithPrec 12210012 24)), (.singleton 0)⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-47295336) 24) (Dyadic.ofIntWithPrec (-45309917) 24)), (.singleton 0)⟩
  F := (5911917 / 2097152)
  G := (11806161 / 16777216)
  gamma := (10619589 / 16777216)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S1P024To032

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.QuarticCharts

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P085

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterCell 85) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-14415057) 24) (Dyadic.ofIntWithPrec (-14043603) 24)), (.Icc (Dyadic.ofIntWithPrec (-9050486) 24) (Dyadic.ofIntWithPrec (-8732456) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 16871239 24) (Dyadic.ofIntWithPrec 17474913 24)), (.Icc (Dyadic.ofIntWithPrec 6774409 24) (Dyadic.ofIntWithPrec 7330730 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 8337324 24) (Dyadic.ofIntWithPrec 8753812 24)), (.Icc (Dyadic.ofIntWithPrec 341299 24) (Dyadic.ofIntWithPrec 750590 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-18348194) 24) (Dyadic.ofIntWithPrec (-18248201) 24)), (.Icc (Dyadic.ofIntWithPrec (-3170016) 24) (Dyadic.ofIntWithPrec (-3066932) 24))⟩
  F := (9310011 / 8388608)
  G := (2161367 / 4194304)
  gamma := (869451 / 1048576)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P085

module

public import EHP.Certificates.QuarticAdaptive
public import EHP.Certificates.ParameterRanges

@[expose] public section

open Inclusion

namespace EHP.QuarticCertificates.S2P024To028

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def parameterBox : ComplexDyadicInterval := quarticChartBox 2 (quarticParameterRange 24 28) 60

def input : QuarticInput where
  E := ⟨(.Icc (Dyadic.ofIntWithPrec (-5398028) 24) (Dyadic.ofIntWithPrec (-4499457) 24)), (.Icc (Dyadic.ofIntWithPrec (-16386097) 24) (Dyadic.ofIntWithPrec (-15682480) 24))⟩
  J := ⟨(.Icc (Dyadic.ofIntWithPrec 5171951 24) (Dyadic.ofIntWithPrec 6302457 24)), (.Icc (Dyadic.ofIntWithPrec 13038527 24) (Dyadic.ofIntWithPrec 13947169 24))⟩
  C := ⟨(.Icc (Dyadic.ofIntWithPrec 7686078 24) (Dyadic.ofIntWithPrec 8425047 24)), (.Icc (Dyadic.ofIntWithPrec (-250050) 24) (Dyadic.ofIntWithPrec 709803 24))⟩
  Z := ⟨(.Icc (Dyadic.ofIntWithPrec (-14656407) 24) (Dyadic.ofIntWithPrec (-14507919) 24)), (.Icc (Dyadic.ofIntWithPrec (-1624673) 24) (Dyadic.ofIntWithPrec (-1370518) 24))⟩
  F := (3686545 / 4194304)
  G := (4098355 / 8388608)
  gamma := (1794723 / 2097152)

theorem input_checked : quarticInputCheck parameterBox 60 input = true := by
  decide +kernel

end EHP.QuarticCertificates.S2P024To028

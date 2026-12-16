module

public import EHP.Certificates.Generated.QuinticDisk.Row14.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row14.Group01

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row14 : Covered 14 623 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d14b0000
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .angle
d14b0001
d14b0002))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
d14b0003
d14b0004)
d14b0005))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
d14b0006
d14b0007)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d14b0008
d14b0009)
d14b0010)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
d14b0011
d14b0012)
d14b0013)
d14b0014)
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
d14b0015
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d14b0016
d14b0017))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d14b0018
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d14b0019
d14b0020)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
d14b0021
d14b0022)
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d14b0023
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d14b0024
d14b0025)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
d14b0026
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d14b0027
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d14b0028
d14b0029))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d14b0030
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d14b0031
d14b0032)
d14b0033))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
d14b0034
d14b0035))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row10.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row10.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row10.Group02

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row10 : Covered 10 534 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d10b0000
d10b0001)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d10b0002
d10b0003)
d10b0004)
d10b0005))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d10b0006
d10b0007)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d10b0008
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-49152⟩⟩) .realPart
d10b0009
d10b0010))
d10b0011)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d10b0012
d10b0013)
d10b0014)
d10b0015)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d10b0016
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d10b0017
d10b0018))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d10b0019
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d10b0020
d10b0021))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
d10b0022
d10b0023)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d10b0024
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d10b0025
d10b0026)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d10b0027
d10b0028))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
d10b0029
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d10b0030
d10b0031))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
d10b0032
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d10b0033
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d10b0034
d10b0035))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d10b0036
d10b0037)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d10b0038
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d10b0039
d10b0040))
d10b0041)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨49152,98304⟩⟩) .angle
d10b0042
d10b0043)
d10b0044)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d10b0045
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
d10b0046
d10b0047)
d10b0048)))))

end EHP.Certificates.QuinticDisk

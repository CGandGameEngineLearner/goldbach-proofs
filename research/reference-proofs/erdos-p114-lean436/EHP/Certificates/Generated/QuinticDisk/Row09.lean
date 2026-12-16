module

public import EHP.Certificates.Generated.QuinticDisk.Row09.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row09.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row09.Group02

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row09 : Covered 9 514 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d09b0000
d09b0001)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .realPart
d09b0002
d09b0003)
d09b0004)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d09b0005
d09b0006)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d09b0007
d09b0008)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d09b0009
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .angle
d09b0010
d09b0011)
d09b0012))
d09b0013)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d09b0014
d09b0015)
d09b0016)
d09b0017)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .realPart
d09b0018
d09b0019)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d09b0020
d09b0021)
d09b0022))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d09b0023
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d09b0024
d09b0025))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d09b0026
d09b0027)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d09b0028
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d09b0029
d09b0030)
d09b0031)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d09b0032
d09b0033))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
d09b0034
d09b0035)
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d09b0036
d09b0037))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
d09b0038
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .imagPart
d09b0039
d09b0040)))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d09b0041
d09b0042)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d09b0043
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d09b0044
d09b0045))
d09b0046)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d09b0047
d09b0048)
d09b0049)
d09b0050)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d09b0051
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
d09b0052
d09b0053)
d09b0054)))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row08.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row08.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row08.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row08.Group03

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row08 : Covered 8 482 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d08b0000
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .realPart
d08b0001
d08b0002)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d08b0003
d08b0004)))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d08b0005
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d08b0006
d08b0007)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
d08b0008
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d08b0009
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .angle
d08b0010
d08b0011)
d08b0012))
d08b0013)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d08b0014
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨24576,49152⟩⟩) .imagPart
d08b0015
d08b0016))
d08b0017)
d08b0018)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d08b0019
d08b0020)
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d08b0021
d08b0022))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .realPart
d08b0023
d08b0024)
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
d08b0025
d08b0026)
d08b0027))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d08b0028
d08b0029)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d08b0030
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d08b0031
d08b0032)
d08b0033)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d08b0034
d08b0035)
d08b0036))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d08b0037
d08b0038)
d08b0039)
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d08b0040
d08b0041))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
d08b0042
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d08b0043
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d08b0044
d08b0045))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d08b0046
d08b0047)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d08b0048
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d08b0049
d08b0050))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨24576,49152⟩⟩) .angle
d08b0051
d08b0052))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d08b0053
d08b0054)
d08b0055)
d08b0056)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d08b0057
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d08b0058
d08b0059)
d08b0060)
d08b0061)))))

end EHP.Certificates.QuinticDisk

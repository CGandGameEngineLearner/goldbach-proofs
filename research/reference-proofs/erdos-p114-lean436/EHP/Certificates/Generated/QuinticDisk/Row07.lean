module

public import EHP.Certificates.Generated.QuinticDisk.Row07.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row07.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row07.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row07.Group03

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row07 : Covered 7 450 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d07b0000
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .realPart
d07b0001
d07b0002))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d07b0003
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d07b0004
d07b0005)))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d07b0006
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d07b0007
d07b0008)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
d07b0009
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d07b0010
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .angle
d07b0011
d07b0012)
d07b0013))
d07b0014)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d07b0015
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨24576,49152⟩⟩) .imagPart
d07b0016
d07b0017))
d07b0018)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨0,49152⟩⟩) .realPart
d07b0019
d07b0020))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
d07b0021
d07b0022)
d07b0023)
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d07b0024
d07b0025))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .realPart
d07b0026
d07b0027)
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
d07b0028
d07b0029)
d07b0030))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d07b0031
d07b0032)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d07b0033
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
d07b0034
d07b0035)
d07b0036)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d07b0037
d07b0038)
d07b0039))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d07b0040
d07b0041)
d07b0042)
d07b0043)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
d07b0044
d07b0045)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d07b0046
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d07b0047
d07b0048))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d07b0049
d07b0050)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d07b0051
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d07b0052
d07b0053))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,49152⟩⟩) .imagPart
d07b0054
d07b0055)
d07b0056))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d07b0057
d07b0058)
d07b0059)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d07b0060
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d07b0061
d07b0062)
d07b0063)
d07b0064)))))

end EHP.Certificates.QuinticDisk

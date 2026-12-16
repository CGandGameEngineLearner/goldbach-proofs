module

public import EHP.Certificates.Generated.QuinticDisk.Row04.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row04.Group06

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row04 : Covered 4 335 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .realPart
d04b0000
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d04b0001
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .realPart
d04b0002
d04b0003)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d04b0004
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d04b0005
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .realPart
d04b0006
d04b0007))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d04b0008
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨-98304,-73728⟩⟩) .realPart
d04b0009
d04b0010)
d04b0011)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d04b0012
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .realPart
d04b0013
d04b0014)
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d04b0015
d04b0016))))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d04b0017
(covered_split (b := ⟨0,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d04b0018
(covered_split (b := ⟨0,64,⟨-24576,0⟩,⟨-49152,0⟩⟩) .realPart
d04b0019
d04b0020))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d04b0021
d04b0022))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d04b0023
d04b0024)
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
d04b0025
d04b0026)
d04b0027))
d04b0028)
(covered_split (b := ⟨4,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
d04b0029
d04b0030))
(covered_split (b := ⟨8,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d04b0031
d04b0032)
d04b0033))
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d04b0034
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d04b0035
d04b0036))
(covered_split (b := ⟨16,32,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
d04b0037
d04b0038)
d04b0039)))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d04b0040
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d04b0041
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d04b0042
d04b0043)
d04b0044)))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .realPart
d04b0045
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
d04b0046
d04b0047))
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,98304⟩⟩) .realPart
d04b0048
d04b0049))
(covered_split (b := ⟨32,64,⟨-24576,0⟩,⟨0,98304⟩⟩) .angle
d04b0050
d04b0051))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d04b0052
(covered_split (b := ⟨64,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
d04b0053
(covered_split (b := ⟨64,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d04b0054
d04b0055)
d04b0056)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .realPart
d04b0057
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
d04b0058
(covered_split (b := ⟨80,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
d04b0059
d04b0060))
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,98304⟩⟩) .angle
d04b0061
d04b0062)))
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
d04b0063
d04b0064))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d04b0065
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,73728⟩⟩) .imagPart
d04b0066
d04b0067)
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .imagPart
d04b0068
d04b0069)
(covered_split (b := ⟨112,128,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .imagPart
d04b0070
d04b0071)))
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨49152,73728⟩⟩) .angle
d04b0072
d04b0073)
d04b0074)
d04b0075)))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d04b0076
d04b0077)
d04b0078)
d04b0079)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,24576⟩,⟨-98304,-49152⟩⟩) .realPart
d04b0080
d04b0081)
d04b0082)
d04b0083)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d04b0084
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .realPart
d04b0085
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .angle
d04b0086
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .imagPart
d04b0087
d04b0088))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨0,49152⟩⟩) .realPart
d04b0089
d04b0090)
d04b0091)
d04b0092)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d04b0093
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .realPart
d04b0094
d04b0095)
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,36864⟩⟩) .angle
d04b0096
d04b0097)
d04b0098)))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d04b0099
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d04b0100
d04b0101))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d04b0102
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨12288,24576⟩⟩) .imagPart
d04b0103
d04b0104))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,98304⟩,⟨24576,49152⟩⟩) .realPart
d04b0105
d04b0106)
d04b0107))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d04b0108
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨49152,73728⟩⟩) .imagPart
d04b0109
d04b0110)
d04b0111))
d04b0112)
d04b0113)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d04b0114
d04b0115)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d04b0116
d04b0117)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d04b0118
d04b0119)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
d04b0120
d04b0121)))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d04b0122
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d04b0123
d04b0124)
d04b0125)))
d04b0126)))))

end EHP.Certificates.QuinticDisk

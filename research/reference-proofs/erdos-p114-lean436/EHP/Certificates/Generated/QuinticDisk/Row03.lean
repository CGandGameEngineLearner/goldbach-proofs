module

public import EHP.Certificates.Generated.QuinticDisk.Row03.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row03.Group07

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row03 : Covered 3 284 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .realPart
d03b0000
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d03b0001
d03b0002))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d03b0003
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .angle
d03b0004
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d03b0005
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d03b0006
d03b0007)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d03b0008
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .realPart
d03b0009
d03b0010)
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨-73728,-49152⟩⟩) .realPart
d03b0011
d03b0012)
d03b0013))))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d03b0014
(covered_split (b := ⟨0,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d03b0015
(covered_split (b := ⟨0,64,⟨-24576,0⟩,⟨-49152,0⟩⟩) .realPart
d03b0016
d03b0017))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d03b0018
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-49152,-24576⟩⟩) .imagPart
d03b0019
d03b0020)
d03b0021)))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d03b0022
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0023
d03b0024))
(covered_split (b := ⟨1,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d03b0025
d03b0026))
(covered_split (b := ⟨2,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d03b0027
d03b0028))
d03b0029)
(covered_split (b := ⟨4,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨4,8,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d03b0030
d03b0031)
d03b0032))
(covered_split (b := ⟨8,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d03b0033
d03b0034)
d03b0035))
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d03b0036
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0037
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0038
d03b0039)))
(covered_split (b := ⟨16,32,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
d03b0040
d03b0041)
d03b0042)))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d03b0043
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0044
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0045
d03b0046)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0047
(covered_split (b := ⟨48,64,⟨-61440,-49152⟩,⟨49152,98304⟩⟩) .realPart
d03b0048
d03b0049)))))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .realPart
d03b0050
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
d03b0051
d03b0052))
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,98304⟩⟩) .realPart
d03b0053
d03b0054))
(covered_split (b := ⟨32,64,⟨-24576,0⟩,⟨0,98304⟩⟩) .angle
d03b0055
d03b0056))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d03b0057
(covered_split (b := ⟨64,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
d03b0058
(covered_split (b := ⟨64,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d03b0059
d03b0060)
d03b0061)
d03b0062)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .realPart
d03b0063
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
d03b0064
d03b0065)
(covered_split (b := ⟨80,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
d03b0066
d03b0067))
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .angle
d03b0068
d03b0069)
d03b0070)))
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨0,49152⟩⟩) .realPart
d03b0071
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨24576,49152⟩⟩) .imagPart
d03b0072
d03b0073))
d03b0074))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,49152⟩⟩) .imagPart
d03b0075
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨0,49152⟩⟩) .realPart
d03b0076
d03b0077))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,73728⟩⟩) .imagPart
d03b0078
(covered_split (b := ⟨96,128,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .realPart
d03b0079
d03b0080)
d03b0081))
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .imagPart
d03b0082
(covered_split (b := ⟨96,128,⟨-36864,-24576⟩,⟨73728,98304⟩⟩) .angle
d03b0083
d03b0084)))
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨49152,73728⟩⟩) .angle
d03b0085
d03b0086)
d03b0087)
d03b0088)))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d03b0089
d03b0090)
d03b0091)
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d03b0092
d03b0093))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,24576⟩,⟨-98304,-49152⟩⟩) .realPart
d03b0094
d03b0095)
d03b0096)
d03b0097)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d03b0098
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .realPart
d03b0099
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .angle
d03b0100
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .imagPart
d03b0101
d03b0102))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d03b0103
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
d03b0104
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨24576,49152⟩⟩) .imagPart
d03b0105
d03b0106)))
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d03b0107
d03b0108))
d03b0109)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d03b0110
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,73728⟩,⟨24576,49152⟩⟩) .realPart
d03b0111
(covered_split (b := ⟨0,16,⟨49152,73728⟩,⟨36864,49152⟩⟩) .imagPart
d03b0112
d03b0113))
(covered_split (b := ⟨16,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d03b0114
d03b0115))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,36864⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨24576,36864⟩⟩) .angle
d03b0116
d03b0117)
d03b0118)
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨36864,49152⟩⟩) .angle
d03b0119
d03b0120))))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d03b0121
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d03b0122
d03b0123)
d03b0124))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
d03b0125
d03b0126)
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
d03b0127
d03b0128)
d03b0129)
(covered_split (b := ⟨48,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
d03b0130
d03b0131)))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d03b0132
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨49152,73728⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨49152,61440⟩⟩) .angle
d03b0133
d03b0134)
d03b0135)
d03b0136)
d03b0137))
d03b0138)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
d03b0139
d03b0140)
d03b0141)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
d03b0142
d03b0143)
d03b0144)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d03b0145
d03b0146)
(covered_split (b := ⟨80,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
d03b0147
d03b0148))
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
d03b0149
d03b0150)))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
d03b0151
d03b0152)
d03b0153)
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
d03b0154
d03b0155)
(covered_split (b := ⟨112,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
d03b0156
d03b0157))
d03b0158)))
d03b0159)))))

end EHP.Certificates.QuinticDisk

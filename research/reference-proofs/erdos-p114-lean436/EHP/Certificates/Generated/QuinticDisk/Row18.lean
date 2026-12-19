module

public import EHP.Certificates.Generated.QuinticDisk.Row18.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group11
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group12
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group13
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group14
public import EHP.Certificates.Generated.QuinticDisk.Row18.Group15

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row18 : Covered 18 879 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d18b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d18b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d18b0003
d18b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d18b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d18b0007
d18b0008)
d18b0009)
d18b0010)
d18b0011)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d18b0012
d18b0013)
d18b0014)
d18b0015)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d18b0016
d18b0017)
d18b0018)
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0019
d18b0020)))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d18b0021
d18b0022))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d18b0023
(covered_split (b := ⟨0,8,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d18b0024
d18b0025)
d18b0026))
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩) .imagPart
d18b0027
d18b0028)
d18b0029)
d18b0030)
(covered_split (b := ⟨4,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨4,8,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩) .imagPart
d18b0031
d18b0032)
d18b0033)))
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d18b0034
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d18b0035
d18b0036)))
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d18b0037
d18b0038)
d18b0039)
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d18b0040
d18b0041)))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d18b0042
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d18b0043
d18b0044)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .angle
d18b0045
d18b0046)
d18b0047)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .realPart
d18b0048
d18b0049)
d18b0050)
d18b0051))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d18b0052
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d18b0053
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
d18b0054
d18b0055)))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d18b0056
d18b0057)
d18b0058)
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d18b0059
d18b0060)
(covered_split (b := ⟨32,64,⟨-61440,-49152⟩,⟨-49152,0⟩⟩) .realPart
d18b0061
d18b0062)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0063
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-86016,-73728⟩⟩) .angle
d18b0064
d18b0065))
d18b0066)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d18b0067
d18b0068)
d18b0069))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d18b0070
d18b0071)
d18b0072))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d18b0073
d18b0074)
d18b0075)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d18b0076
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d18b0077
d18b0078))
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d18b0079
d18b0080)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d18b0081
d18b0082)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d18b0083
d18b0084)
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d18b0085
d18b0086)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d18b0087
d18b0088)
d18b0089)
d18b0090)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d18b0091
d18b0092)
d18b0093)
d18b0094))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d18b0095
d18b0096)
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d18b0097
d18b0098))
d18b0099)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d18b0100
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨0,49152⟩⟩) .angle
d18b0101
d18b0102))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d18b0103
d18b0104)))
d18b0105)
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
d18b0106
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d18b0107
d18b0108))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
d18b0109
d18b0110))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,49152⟩⟩) .imagPart
d18b0111
d18b0112)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,73728⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d18b0113
d18b0114)
d18b0115)
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .imagPart
d18b0116
d18b0117)
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .imagPart
d18b0118
d18b0119))
d18b0120))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d18b0121
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d18b0122
d18b0123)
d18b0124))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d18b0125
d18b0126)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .imagPart
d18b0127
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0128
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d18b0129
(covered_split (b := ⟨0,32,⟨36864,49152⟩,⟨-86016,-73728⟩⟩) .realPart
d18b0130
d18b0131))
d18b0132)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d18b0133
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .realPart
d18b0134
d18b0135)
d18b0136)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0137
d18b0138)
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .imagPart
d18b0139
(covered_split (b := ⟨96,128,⟨24576,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0140
d18b0141)))
d18b0142))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0143
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .realPart
d18b0144
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨-79872,-73728⟩⟩) .imagPart
d18b0145
d18b0146))
(covered_split (b := ⟨16,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .realPart
d18b0147
d18b0148))
(covered_split (b := ⟨32,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d18b0149
d18b0150))
d18b0151)
d18b0152))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .realPart
d18b0153
d18b0154)
(covered_split (b := ⟨16,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .realPart
d18b0155
d18b0156))
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-67584⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨61440,67584⟩,⟨-73728,-67584⟩⟩) .angle
d18b0157
d18b0158)
d18b0159)
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-67584,-61440⟩⟩) .imagPart
d18b0160
(covered_split (b := ⟨0,16,⟨67584,73728⟩,⟨-67584,-61440⟩⟩) .angle
d18b0161
d18b0162)))
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-73728,-67584⟩⟩) .imagPart
d18b0163
d18b0164)
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-67584,-61440⟩⟩) .imagPart
d18b0165
(covered_split (b := ⟨16,32,⟨67584,73728⟩,⟨-67584,-61440⟩⟩) .angle
d18b0166
d18b0167)))))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0168
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-55296⟩⟩) .imagPart
d18b0169
(covered_split (b := ⟨0,16,⟨67584,73728⟩,⟨-61440,-55296⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨67584,73728⟩,⟨-61440,-55296⟩⟩) .realPart
d18b0170
d18b0171)
d18b0172))
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-55296,-49152⟩⟩) .imagPart
d18b0173
d18b0174))
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0175
(covered_split (b := ⟨16,32,⟨67584,73728⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨67584,73728⟩,⟨-61440,-55296⟩⟩) .angle
d18b0176
d18b0177)
d18b0178)))))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
d18b0179
d18b0180)
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨61440,67584⟩,⟨-73728,-61440⟩⟩) .realPart
d18b0181
d18b0182)
(covered_split (b := ⟨32,48,⟨67584,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d18b0183
(covered_split (b := ⟨32,48,⟨67584,73728⟩,⟨-67584,-61440⟩⟩) .angle
d18b0184
d18b0185)))
(covered_split (b := ⟨48,64,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d18b0186
d18b0187)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0188
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0189
d18b0190)
d18b0191))))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d18b0192
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-55296⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-55296⟩⟩) .angle
d18b0193
d18b0194)
d18b0195)
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-55296,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .imagPart
d18b0196
d18b0197)
(covered_split (b := ⟨8,16,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .imagPart
d18b0198
d18b0199))
d18b0200))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-61440,-55296⟩⟩) .angle
d18b0201
d18b0202)
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .angle
d18b0203
d18b0204))
d18b0205))
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d18b0206
d18b0207)
d18b0208)
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d18b0209
d18b0210)))
d18b0211))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-98304,-73728⟩⟩) .realPart
d18b0212
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d18b0213
d18b0214)
(covered_split (b := ⟨96,128,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d18b0215
d18b0216))
d18b0217))
d18b0218)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d18b0219
(covered_split (b := ⟨64,96,⟨61440,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨61440,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,80,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d18b0220
d18b0221)
d18b0222)
d18b0223))
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨73728,86016⟩,⟨-73728,-49152⟩⟩) .realPart
d18b0224
(covered_split (b := ⟨64,96,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
d18b0225
d18b0226))
d18b0227))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d18b0228
d18b0229)
d18b0230)
d18b0231)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d18b0232
d18b0233)
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d18b0234
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-36864⟩⟩) .angle
d18b0235
d18b0236)
d18b0237))
d18b0238)
d18b0239)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-49152,-43008⟩⟩) .angle
d18b0240
d18b0241)
d18b0242)
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .imagPart
d18b0243
d18b0244)
d18b0245)
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-43008,-36864⟩⟩) .imagPart
d18b0246
(covered_split (b := ⟨0,16,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .angle
d18b0247
d18b0248))))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d18b0249
(covered_split (b := ⟨16,32,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
d18b0250
d18b0251)
d18b0252)))
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-36864,-24576⟩⟩) .imagPart
d18b0253
(covered_split (b := ⟨0,32,⟨79872,86016⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-36864,-24576⟩⟩) .realPart
d18b0254
d18b0255)
d18b0256)))
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d18b0257
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-30720⟩⟩) .imagPart
d18b0258
d18b0259)
d18b0260)
d18b0261))
d18b0262))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d18b0263
d18b0264)
d18b0265)
d18b0266)
d18b0267))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d18b0268
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d18b0269
d18b0270))
d18b0271)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d18b0272
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
d18b0273
d18b0274)
d18b0275)
d18b0276)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d18b0277
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d18b0278
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .realPart
d18b0279
d18b0280)
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
d18b0281
d18b0282))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d18b0283
d18b0284)
d18b0285)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d18b0286
d18b0287)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d18b0288
d18b0289)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d18b0290
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d18b0291
(covered_split (b := ⟨64,96,⟨24576,49152⟩,⟨73728,98304⟩⟩) .angle
d18b0292
d18b0293))
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d18b0294
(covered_split (b := ⟨96,128,⟨24576,49152⟩,⟨73728,98304⟩⟩) .angle
d18b0295
d18b0296))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d18b0297
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨49152,73728⟩⟩) .imagPart
d18b0298
d18b0299)
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨73728,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨73728,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,61440⟩,⟨73728,98304⟩⟩) .realPart
d18b0300
d18b0301)
d18b0302)
d18b0303))))))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row23.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row23.Group11

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row23 : Covered 23 994 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d23b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d23b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d23b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d23b0003
d23b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d23b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d23b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d23b0007
d23b0008)
d23b0009)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d23b0010
d23b0011))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d23b0012
d23b0013)
d23b0014)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
d23b0015
d23b0016))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d23b0017
d23b0018)
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d23b0019
d23b0020))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
d23b0021
d23b0022)))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0023
d23b0024)
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d23b0025
d23b0026))
d23b0027)
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d23b0028
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0029
d23b0030)
d23b0031)))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0032
(covered_split (b := ⟨16,32,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d23b0033
d23b0034))
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d23b0035
d23b0036))
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0037
d23b0038)
(covered_split (b := ⟨24,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d23b0039
d23b0040))
d23b0041)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0042
d23b0043)
d23b0044)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .angle
d23b0045
d23b0046)
d23b0047)
d23b0048))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d23b0049
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d23b0050
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d23b0051
d23b0052)
d23b0053)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d23b0054
d23b0055))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d23b0056
d23b0057)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d23b0058
d23b0059)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d23b0060
d23b0061)))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d23b0062
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d23b0063
d23b0064)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .realPart
d23b0065
d23b0066)
d23b0067)
d23b0068)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d23b0069
d23b0070)
d23b0071)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .angle
d23b0072
d23b0073)
d23b0074)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d23b0075
d23b0076)
d23b0077))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d23b0078
d23b0079)
d23b0080))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
d23b0081
d23b0082)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d23b0083
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d23b0084
d23b0085)
d23b0086))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d23b0087
d23b0088)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d23b0089
d23b0090)
d23b0091)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d23b0092
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d23b0093
d23b0094))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d23b0095
d23b0096)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
d23b0097
d23b0098))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d23b0099
d23b0100)
d23b0101)
d23b0102)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d23b0103
d23b0104)
d23b0105))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d23b0106
d23b0107)
d23b0108)
d23b0109)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-86016⟩,⟨0,49152⟩⟩) .angle
d23b0110
d23b0111)
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨0,49152⟩⟩) .angle
d23b0112
d23b0113))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d23b0114
d23b0115)))
d23b0116)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d23b0117
d23b0118)
d23b0119)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d23b0120
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d23b0121
d23b0122)
d23b0123))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d23b0124
d23b0125)
d23b0126)
d23b0127)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-73728,-61440⟩,⟨0,49152⟩⟩) .angle
d23b0128
d23b0129)
d23b0130)
d23b0131))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d23b0132
d23b0133)
d23b0134)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d23b0135
d23b0136)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d23b0137
d23b0138))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d23b0139
d23b0140)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d23b0141
d23b0142)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-86016⟩⟩) .angle
d23b0143
d23b0144)
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d23b0145
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d23b0146
d23b0147)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d23b0148
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
d23b0149
d23b0150)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d23b0151
d23b0152)
d23b0153))
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d23b0154
d23b0155))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d23b0156
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d23b0157
d23b0158)
d23b0159)
d23b0160)
d23b0161))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
d23b0162
d23b0163)
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d23b0164
d23b0165)
d23b0166))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d23b0167
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d23b0168
d23b0169)
d23b0170)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d23b0171
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
d23b0172
d23b0173))
d23b0174))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d23b0175
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d23b0176
d23b0177)
d23b0178)
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d23b0179
d23b0180))
d23b0181)
d23b0182))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0183
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
d23b0184
d23b0185))
d23b0186)
d23b0187)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d23b0188
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
d23b0189
d23b0190))
d23b0191)
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-36864,-24576⟩⟩) .imagPart
d23b0192
d23b0193))
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d23b0194
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
d23b0195
d23b0196))
d23b0197))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d23b0198
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d23b0199
d23b0200)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
d23b0201
d23b0202)
d23b0203))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d23b0204
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d23b0205
d23b0206)
d23b0207)
d23b0208))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d23b0209
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
d23b0210
d23b0211)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d23b0212
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d23b0213
d23b0214)
d23b0215))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d23b0216
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d23b0217
d23b0218)
d23b0219))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d23b0220
d23b0221)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d23b0222
d23b0223)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d23b0224
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
d23b0225
d23b0226))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d23b0227
d23b0228))))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row22.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group11
public import EHP.Certificates.Generated.QuinticDisk.Row22.Group12

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row22 : Covered 22 981 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d22b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d22b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d22b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d22b0003
d22b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d22b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d22b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d22b0007
d22b0008)
d22b0009)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d22b0010
d22b0011))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d22b0012
d22b0013)
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d22b0014
d22b0015))
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
d22b0016
d22b0017))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d22b0018
d22b0019)
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d22b0020
d22b0021))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
d22b0022
d22b0023)))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d22b0024
(covered_split (b := ⟨0,8,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d22b0025
d22b0026))
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0027
d22b0028)
d22b0029))
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d22b0030
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0031
d22b0032)))
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d22b0033
d22b0034)
d22b0035))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d22b0036
(covered_split (b := ⟨16,32,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d22b0037
d22b0038))
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d22b0039
d22b0040))
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨16,24,⟨-86016,-79872⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0041
d22b0042)
d22b0043)
(covered_split (b := ⟨24,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d22b0044
d22b0045))
d22b0046)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .angle
d22b0047
d22b0048)
d22b0049)
d22b0050)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .angle
d22b0051
d22b0052)
d22b0053)
d22b0054))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d22b0055
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d22b0056
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d22b0057
d22b0058)
d22b0059)
d22b0060)))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d22b0061
d22b0062)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d22b0063
d22b0064)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d22b0065
d22b0066)))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d22b0067
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d22b0068
d22b0069)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0070
d22b0071)
d22b0072)
d22b0073)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d22b0074
d22b0075)
d22b0076)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .realPart
d22b0077
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-86016,-73728⟩⟩) .angle
d22b0078
d22b0079))
d22b0080)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d22b0081
d22b0082)
d22b0083))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d22b0084
d22b0085)
d22b0086))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d22b0087
d22b0088)
d22b0089)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d22b0090
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d22b0091
d22b0092)
d22b0093))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d22b0094
d22b0095)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d22b0096
d22b0097)
d22b0098)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d22b0099
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d22b0100
d22b0101))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d22b0102
d22b0103)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d22b0104
d22b0105))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d22b0106
d22b0107)
d22b0108)
d22b0109)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d22b0110
d22b0111)
d22b0112))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d22b0113
d22b0114)
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d22b0115
d22b0116))
d22b0117)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-86016⟩,⟨0,49152⟩⟩) .angle
d22b0118
d22b0119)
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨0,49152⟩⟩) .angle
d22b0120
d22b0121))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d22b0122
d22b0123)))
d22b0124)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d22b0125
d22b0126)
d22b0127)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d22b0128
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d22b0129
d22b0130)
d22b0131))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d22b0132
d22b0133)
d22b0134)
d22b0135)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-73728,-61440⟩,⟨0,49152⟩⟩) .angle
d22b0136
d22b0137)
d22b0138)
d22b0139))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d22b0140
d22b0141)
d22b0142)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d22b0143
d22b0144)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d22b0145
d22b0146))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d22b0147
d22b0148)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d22b0149
d22b0150)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-86016⟩⟩) .angle
d22b0151
d22b0152)
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d22b0153
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d22b0154
d22b0155)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d22b0156
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
d22b0157
d22b0158)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d22b0159
d22b0160)
d22b0161))
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d22b0162
d22b0163))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d22b0164
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d22b0165
d22b0166)
d22b0167)
d22b0168)
d22b0169))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
d22b0170
d22b0171)
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d22b0172
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-67584,-61440⟩⟩) .imagPart
d22b0173
d22b0174))
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d22b0175
d22b0176)))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d22b0177
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d22b0178
d22b0179)
d22b0180)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d22b0181
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
d22b0182
d22b0183))
d22b0184))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d22b0185
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d22b0186
d22b0187)
d22b0188)
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d22b0189
d22b0190))
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
d22b0191
d22b0192))
d22b0193))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d22b0194
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0195
d22b0196))
d22b0197)
d22b0198)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d22b0199
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
d22b0200
d22b0201))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d22b0202
d22b0203))
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-36864,-24576⟩⟩) .imagPart
d22b0204
d22b0205))
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d22b0206
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .realPart
d22b0207
d22b0208)
d22b0209))
d22b0210))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d22b0211
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d22b0212
d22b0213)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .angle
d22b0214
d22b0215)
d22b0216)
d22b0217))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-98304,-73728⟩⟩) .realPart
d22b0218
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d22b0219
d22b0220)
d22b0221))
d22b0222)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d22b0223
d22b0224)
d22b0225)
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
d22b0226
d22b0227)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d22b0228
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
d22b0229
d22b0230)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d22b0231
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d22b0232
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d22b0233
d22b0234))
d22b0235))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d22b0236
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d22b0237
d22b0238)
d22b0239))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨49152,98304⟩⟩) .angle
d22b0240
d22b0241)
d22b0242)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d22b0243
d22b0244)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d22b0245
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
d22b0246
d22b0247))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d22b0248
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .realPart
d22b0249
d22b0250)))))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row31.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row31.Group10

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row31 : Covered 31 1071 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d31b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d31b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d31b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d31b0003
d31b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d31b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d31b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d31b0007
d31b0008)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d31b0009
d31b0010))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
d31b0011
d31b0012)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
d31b0013
d31b0014))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d31b0015
d31b0016)
d31b0017))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d31b0018
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d31b0019
d31b0020))
d31b0021)
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .angle
d31b0022
d31b0023))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d31b0024
d31b0025)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d31b0026
d31b0027)
d31b0028)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d31b0029
d31b0030)
d31b0031)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d31b0032
d31b0033))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-98304,-49152⟩⟩) .realPart
d31b0034
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0035
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d31b0036
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d31b0037
d31b0038))))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d31b0039
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d31b0040
d31b0041)
d31b0042)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0043
d31b0044))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d31b0045
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .imagPart
d31b0046
d31b0047))
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨32,40,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d31b0048
d31b0049)
d31b0050)
d31b0051))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d31b0052
d31b0053)
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d31b0054
d31b0055)
d31b0056)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d31b0057
d31b0058)
d31b0059)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d31b0060
d31b0061)
d31b0062)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .angle
d31b0063
d31b0064)
d31b0065)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0066
d31b0067))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d31b0068
d31b0069)
d31b0070))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-49152,-24576⟩,⟨-49152,0⟩⟩) .angle
d31b0071
d31b0072)
d31b0073)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d31b0074
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d31b0075
d31b0076)
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d31b0077
d31b0078))
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d31b0079
d31b0080)))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d31b0081
d31b0082)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d31b0083
d31b0084)
d31b0085)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d31b0086
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d31b0087
d31b0088)
(covered_split (b := ⟨112,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d31b0089
d31b0090)))
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d31b0091
d31b0092)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
d31b0093
d31b0094))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d31b0095
d31b0096)
d31b0097)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
d31b0098
d31b0099))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0100
d31b0101)
d31b0102)
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d31b0103
d31b0104))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0105
d31b0106)
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0107
d31b0108))
d31b0109))
d31b0110)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d31b0111
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .realPart
d31b0112
d31b0113))
d31b0114)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d31b0115
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .angle
d31b0116
d31b0117)
d31b0118)
d31b0119))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0120
d31b0121)
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0122
d31b0123))
d31b0124)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d31b0125
d31b0126)
d31b0127))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0128
d31b0129)
(covered_split (b := ⟨112,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d31b0130
d31b0131))
d31b0132)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d31b0133
d31b0134)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d31b0135
d31b0136))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
d31b0137
d31b0138))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d31b0139
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d31b0140
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d31b0141
d31b0142)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0143
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
d31b0144
d31b0145)))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d31b0146
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d31b0147
d31b0148)
d31b0149)
d31b0150))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d31b0151
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d31b0152
d31b0153)
d31b0154))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d31b0155
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
d31b0156
d31b0157)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0158
d31b0159))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d31b0160
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d31b0161
d31b0162)
d31b0163)
d31b0164)
d31b0165)))))
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d31b0166
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d31b0167
d31b0168)
d31b0169)
d31b0170)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d31b0171
d31b0172)
d31b0173)
d31b0174)
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d31b0175
d31b0176)
d31b0177))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d31b0178
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d31b0179
d31b0180)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .imagPart
d31b0181
d31b0182)))))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d31b0183
d31b0184)
d31b0185)
d31b0186)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d31b0187
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
d31b0188
d31b0189))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d31b0190
d31b0191))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
d31b0192
d31b0193))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d31b0194
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d31b0195
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d31b0196
d31b0197))
d31b0198))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d31b0199
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d31b0200
d31b0201)
d31b0202))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d31b0203
d31b0204)
d31b0205)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d31b0206
d31b0207)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
d31b0208
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d31b0209
d31b0210))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d31b0211
d31b0212))))))

end EHP.Certificates.QuinticDisk

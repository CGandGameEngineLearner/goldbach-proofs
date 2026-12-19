module

public import EHP.Certificates.Generated.QuinticDisk.Row30.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row30.Group10

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row30 : Covered 30 1064 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d30b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d30b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d30b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d30b0003
d30b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d30b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d30b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d30b0007
d30b0008)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d30b0009
d30b0010))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
d30b0011
d30b0012)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
d30b0013
d30b0014))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d30b0015
d30b0016)
d30b0017))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d30b0018
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d30b0019
d30b0020))
d30b0021)
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d30b0022
d30b0023))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d30b0024
d30b0025)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d30b0026
d30b0027)
d30b0028)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
d30b0029
d30b0030)
d30b0031)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d30b0032
d30b0033))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-98304,-49152⟩⟩) .realPart
d30b0034
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0035
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d30b0036
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d30b0037
d30b0038))))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d30b0039
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d30b0040
d30b0041)
d30b0042)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0043
d30b0044))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d30b0045
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .imagPart
d30b0046
d30b0047))
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨32,40,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d30b0048
d30b0049)
d30b0050)
d30b0051))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d30b0052
d30b0053)
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d30b0054
d30b0055)
d30b0056)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d30b0057
d30b0058)
d30b0059)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d30b0060
d30b0061)
d30b0062)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .angle
d30b0063
d30b0064)
d30b0065)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0066
d30b0067))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d30b0068
d30b0069)
d30b0070))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-49152,-24576⟩,⟨-49152,0⟩⟩) .angle
d30b0071
d30b0072)
d30b0073)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d30b0074
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d30b0075
(covered_split (b := ⟨64,80,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d30b0076
d30b0077))
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d30b0078
d30b0079)))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d30b0080
d30b0081)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d30b0082
d30b0083)
d30b0084)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d30b0085
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d30b0086
d30b0087)
d30b0088))
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d30b0089
d30b0090)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
d30b0091
d30b0092))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d30b0093
d30b0094)
d30b0095)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
d30b0096
d30b0097))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d30b0098
d30b0099)
d30b0100)
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d30b0101
d30b0102))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d30b0103
d30b0104)
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d30b0105
d30b0106))
d30b0107))
d30b0108)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d30b0109
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .realPart
d30b0110
d30b0111))
d30b0112)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d30b0113
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d30b0114
d30b0115)
d30b0116))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d30b0117
d30b0118)
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d30b0119
d30b0120))
d30b0121)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d30b0122
d30b0123)
d30b0124))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d30b0125
d30b0126)
d30b0127)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d30b0128
d30b0129)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d30b0130
d30b0131))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
d30b0132
d30b0133))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d30b0134
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d30b0135
d30b0136))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0137
d30b0138))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d30b0139
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d30b0140
d30b0141)
d30b0142)
d30b0143))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d30b0144
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
d30b0145
d30b0146))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d30b0147
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
d30b0148
d30b0149)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0150
d30b0151))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d30b0152
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d30b0153
d30b0154)
d30b0155)
d30b0156)
d30b0157)))))
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
d30b0158
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d30b0159
d30b0160)
d30b0161)
d30b0162)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d30b0163
d30b0164)
d30b0165)
d30b0166)
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d30b0167
d30b0168)
d30b0169))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d30b0170
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d30b0171
d30b0172)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .imagPart
d30b0173
d30b0174)))))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d30b0175
d30b0176)
d30b0177)
d30b0178)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d30b0179
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
d30b0180
d30b0181))
d30b0182)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
d30b0183
d30b0184))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d30b0185
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d30b0186
d30b0187)
d30b0188))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d30b0189
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d30b0190
d30b0191)
d30b0192))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d30b0193
d30b0194)
d30b0195)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d30b0196
d30b0197)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
d30b0198
d30b0199)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d30b0200
d30b0201))))))

end EHP.Certificates.QuinticDisk

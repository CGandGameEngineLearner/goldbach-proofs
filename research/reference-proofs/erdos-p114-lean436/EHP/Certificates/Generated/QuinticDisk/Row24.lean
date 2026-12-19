module

public import EHP.Certificates.Generated.QuinticDisk.Row24.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row24.Group11

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row24 : Covered 24 1007 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d24b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d24b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d24b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d24b0003
d24b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d24b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d24b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d24b0007
d24b0008)
d24b0009)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d24b0010
d24b0011))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d24b0012
d24b0013)
d24b0014)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
d24b0015
d24b0016))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d24b0017
d24b0018)
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d24b0019
d24b0020))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
d24b0021
d24b0022)))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0023
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d24b0024
d24b0025))
d24b0026)
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d24b0027
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d24b0028
d24b0029)))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0030
(covered_split (b := ⟨16,32,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d24b0031
d24b0032))
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d24b0033
d24b0034))
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0035
d24b0036)
(covered_split (b := ⟨24,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0037
d24b0038))
d24b0039)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0040
d24b0041)
d24b0042)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d24b0043
d24b0044)
d24b0045))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-98304,-49152⟩⟩) .realPart
d24b0046
d24b0047)
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d24b0048
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d24b0049
d24b0050)
d24b0051)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d24b0052
d24b0053))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d24b0054
d24b0055)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d24b0056
d24b0057)
d24b0058))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d24b0059
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d24b0060
d24b0061)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .realPart
d24b0062
d24b0063)
d24b0064)
d24b0065)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d24b0066
d24b0067)
d24b0068)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .angle
d24b0069
d24b0070)
d24b0071)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d24b0072
d24b0073)
d24b0074))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d24b0075
d24b0076)
d24b0077))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
d24b0078
d24b0079)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d24b0080
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d24b0081
d24b0082)
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d24b0083
d24b0084)))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d24b0085
d24b0086)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d24b0087
d24b0088)
d24b0089)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d24b0090
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d24b0091
d24b0092))
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d24b0093
d24b0094)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
d24b0095
d24b0096))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d24b0097
d24b0098)
d24b0099)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d24b0100
d24b0101)
d24b0102))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d24b0103
d24b0104)
d24b0105)
d24b0106)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d24b0107
d24b0108)
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d24b0109
d24b0110))
d24b0111))
d24b0112)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d24b0113
d24b0114)
d24b0115)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d24b0116
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d24b0117
d24b0118)
d24b0119))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d24b0120
d24b0121)
d24b0122)
d24b0123)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-73728,-61440⟩,⟨0,49152⟩⟩) .angle
d24b0124
d24b0125)
d24b0126)
d24b0127))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d24b0128
d24b0129)
d24b0130)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d24b0131
d24b0132)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d24b0133
d24b0134))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d24b0135
d24b0136)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d24b0137
d24b0138)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-86016⟩⟩) .angle
d24b0139
d24b0140)
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d24b0141
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d24b0142
d24b0143)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d24b0144
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
d24b0145
d24b0146)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d24b0147
d24b0148)
d24b0149))
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d24b0150
d24b0151))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d24b0152
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d24b0153
d24b0154)
d24b0155)
d24b0156)
d24b0157))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d24b0158
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d24b0159
d24b0160)
d24b0161))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d24b0162
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
d24b0163
d24b0164)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d24b0165
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-73728,-49152⟩⟩) .realPart
d24b0166
d24b0167)))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d24b0168
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d24b0169
d24b0170)
d24b0171)
d24b0172)
d24b0173)
d24b0174))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0175
d24b0176)
d24b0177)
d24b0178)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d24b0179
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
d24b0180
d24b0181))
d24b0182)
d24b0183)
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d24b0184
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
d24b0185
d24b0186))
d24b0187))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d24b0188
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d24b0189
d24b0190)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
d24b0191
d24b0192)
d24b0193))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d24b0194
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d24b0195
d24b0196)
d24b0197)
d24b0198))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d24b0199
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
d24b0200
d24b0201)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d24b0202
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d24b0203
d24b0204)
d24b0205))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d24b0206
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d24b0207
d24b0208)
d24b0209))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d24b0210
d24b0211)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d24b0212
d24b0213)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d24b0214
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
d24b0215
d24b0216))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d24b0217
d24b0218))))))

end EHP.Certificates.QuinticDisk

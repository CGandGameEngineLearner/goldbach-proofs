module

public import EHP.Certificates.Generated.QuinticDisk.Row25.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row25.Group11

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row25 : Covered 25 1026 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d25b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d25b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d25b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d25b0003
d25b0004))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d25b0005
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d25b0006
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d25b0007
d25b0008)
d25b0009)
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d25b0010
d25b0011))))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d25b0012
d25b0013)
d25b0014)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
d25b0015
d25b0016))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d25b0017
d25b0018)
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d25b0019
d25b0020))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
d25b0021
d25b0022)))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0023
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d25b0024
d25b0025))
d25b0026)
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d25b0027
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d25b0028
d25b0029)))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0030
(covered_split (b := ⟨16,32,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d25b0031
d25b0032))
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d25b0033
d25b0034))
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0035
d25b0036)
(covered_split (b := ⟨24,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0037
d25b0038))
d25b0039)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0040
d25b0041)
d25b0042)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d25b0043
d25b0044)
d25b0045))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-98304,-49152⟩⟩) .realPart
d25b0046
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d25b0047
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d25b0048
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d25b0049
d25b0050))))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d25b0051
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d25b0052
d25b0053)
d25b0054)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d25b0055
d25b0056))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d25b0057
(covered_split (b := ⟨32,48,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .imagPart
d25b0058
d25b0059))
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
d25b0060
d25b0061)
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d25b0062
d25b0063)))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d25b0064
d25b0065)
(covered_split (b := ⟨48,64,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d25b0066
d25b0067)))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .realPart
d25b0068
d25b0069)
d25b0070)
d25b0071)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d25b0072
d25b0073)
d25b0074)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .angle
d25b0075
d25b0076)
d25b0077)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d25b0078
d25b0079)
d25b0080))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d25b0081
d25b0082)
d25b0083))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
d25b0084
d25b0085)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d25b0086
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d25b0087
d25b0088)
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d25b0089
d25b0090)))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d25b0091
d25b0092)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d25b0093
d25b0094)
d25b0095)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d25b0096
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d25b0097
d25b0098))
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d25b0099
d25b0100)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
d25b0101
d25b0102))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d25b0103
d25b0104)
d25b0105)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d25b0106
d25b0107)
d25b0108))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d25b0109
d25b0110)
d25b0111)
d25b0112)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d25b0113
d25b0114)
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d25b0115
d25b0116))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .angle
d25b0117
d25b0118)))
d25b0119)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d25b0120
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .realPart
d25b0121
d25b0122))
d25b0123)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .realPart
d25b0124
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d25b0125
d25b0126)
d25b0127))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d25b0128
d25b0129)
(covered_split (b := ⟨80,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d25b0130
d25b0131))
d25b0132)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-73728,-61440⟩,⟨0,49152⟩⟩) .angle
d25b0133
d25b0134)
d25b0135)
d25b0136))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d25b0137
d25b0138)
d25b0139)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d25b0140
d25b0141)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d25b0142
d25b0143))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d25b0144
d25b0145)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d25b0146
d25b0147)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d25b0148
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d25b0149
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d25b0150
d25b0151)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d25b0152
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
d25b0153
d25b0154)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
d25b0155
d25b0156)
d25b0157))
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d25b0158
d25b0159))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d25b0160
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d25b0161
d25b0162)
d25b0163)
d25b0164))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d25b0165
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d25b0166
d25b0167)
d25b0168))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d25b0169
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
d25b0170
d25b0171)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d25b0172
d25b0173)
d25b0174))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d25b0175
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d25b0176
d25b0177)
d25b0178)
d25b0179)
d25b0180)
d25b0181))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d25b0182
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
d25b0183
d25b0184))
d25b0185)
d25b0186)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d25b0187
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
d25b0188
d25b0189))
d25b0190)
d25b0191)
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d25b0192
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
d25b0193
d25b0194))
d25b0195))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d25b0196
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d25b0197
d25b0198)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .imagPart
d25b0199
d25b0200))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d25b0201
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
d25b0202
d25b0203)
d25b0204))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d25b0205
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
d25b0206
d25b0207)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d25b0208
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d25b0209
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d25b0210
d25b0211))
d25b0212))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d25b0213
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d25b0214
d25b0215)
d25b0216))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d25b0217
d25b0218)
d25b0219)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d25b0220
d25b0221)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
d25b0222
d25b0223)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d25b0224
d25b0225))))))

end EHP.Certificates.QuinticDisk

module

public import EHP.Certificates.Generated.QuinticDisk.Row20.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group11
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group12
public import EHP.Certificates.Generated.QuinticDisk.Row20.Group13

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row20 : Covered 20 936 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-73728⟩⟩) .realPart
d20b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d20b0001
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d20b0002
(covered_split (b := ⟨0,32,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-61440,-49152⟩,⟨-86016,-73728⟩⟩) .angle
d20b0003
d20b0004)
d20b0005))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d20b0006
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0007
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
d20b0008
d20b0009)
d20b0010)
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0011
d20b0012))
d20b0013)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-73728,-61440⟩,⟨-73728,-61440⟩⟩) .angle
d20b0014
d20b0015)
d20b0016)
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d20b0017
d20b0018))
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d20b0019
d20b0020)
d20b0021)
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0022
d20b0023)))
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-73728,-49152⟩⟩) .realPart
d20b0024
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-61440,-49152⟩⟩) .angle
d20b0025
d20b0026))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
d20b0027
d20b0028)))))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d20b0029
(covered_split (b := ⟨0,8,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
d20b0030
d20b0031))
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
d20b0032
d20b0033)
d20b0034))
(covered_split (b := ⟨8,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d20b0035
(covered_split (b := ⟨8,16,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .realPart
d20b0036
d20b0037))
(covered_split (b := ⟨8,16,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-86016,-79872⟩,⟨-49152,-24576⟩⟩) .realPart
d20b0038
d20b0039)
d20b0040)))
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
d20b0041
d20b0042)
d20b0043))
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-49152,0⟩⟩) .realPart
d20b0044
(covered_split (b := ⟨16,32,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d20b0045
d20b0046))
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d20b0047
d20b0048)
d20b0049)
d20b0050)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .angle
d20b0051
d20b0052)
d20b0053)
d20b0054)
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨-49152,-24576⟩⟩) .angle
d20b0055
d20b0056)
d20b0057)
d20b0058))))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d20b0059
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d20b0060
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d20b0061
d20b0062)
d20b0063)))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .imagPart
d20b0064
(covered_split (b := ⟨32,48,⟨-86016,-73728⟩,⟨-49152,0⟩⟩) .realPart
d20b0065
d20b0066))
(covered_split (b := ⟨48,64,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
d20b0067
d20b0068))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨-49152,0⟩⟩) .realPart
d20b0069
d20b0070)
d20b0071)
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d20b0072
d20b0073)))))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .realPart
d20b0074
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-86016,-73728⟩⟩) .angle
d20b0075
d20b0076))
d20b0077)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d20b0078
d20b0079)
d20b0080))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .realPart
d20b0081
d20b0082)
d20b0083))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
d20b0084
d20b0085)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-98304,0⟩⟩) .realPart
d20b0086
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d20b0087
d20b0088))
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d20b0089
d20b0090)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d20b0091
d20b0092)))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .imagPart
d20b0093
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-98304,-49152⟩⟩) .angle
d20b0094
d20b0095))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
d20b0096
d20b0097)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d20b0098
d20b0099))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d20b0100
d20b0101)
d20b0102)
d20b0103)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,-49152⟩⟩) .angle
d20b0104
d20b0105)
d20b0106)
d20b0107))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d20b0108
d20b0109)
(covered_split (b := ⟨16,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
d20b0110
d20b0111))
d20b0112)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-86016⟩,⟨0,49152⟩⟩) .angle
d20b0113
d20b0114)
(covered_split (b := ⟨32,64,⟨-86016,-73728⟩,⟨0,49152⟩⟩) .angle
d20b0115
d20b0116))
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d20b0117
d20b0118)))
d20b0119)
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d20b0120
d20b0121)
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-73728,-61440⟩,⟨0,49152⟩⟩) .angle
d20b0122
d20b0123)
d20b0124))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d20b0125
d20b0126)
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨0,49152⟩⟩) .imagPart
d20b0127
d20b0128)))
d20b0129))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d20b0130
d20b0131)
d20b0132)
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d20b0133
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .imagPart
d20b0134
d20b0135)
d20b0136)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d20b0137
(covered_split (b := ⟨64,96,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d20b0138
d20b0139))
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d20b0140
(covered_split (b := ⟨96,128,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d20b0141
d20b0142)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .angle
d20b0143
d20b0144)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-86016⟩⟩) .angle
d20b0145
d20b0146)
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d20b0147
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .imagPart
d20b0148
d20b0149)
d20b0150)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d20b0151
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .realPart
d20b0152
d20b0153)
d20b0154)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .imagPart
d20b0155
d20b0156)
d20b0157)
d20b0158))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d20b0159
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d20b0160
d20b0161)
(covered_split (b := ⟨32,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d20b0162
d20b0163))
d20b0164)
d20b0165))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
d20b0166
d20b0167)
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d20b0168
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-67584,-61440⟩⟩) .imagPart
d20b0169
d20b0170))
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d20b0171
d20b0172)))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0173
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-55296⟩⟩) .imagPart
d20b0174
d20b0175)
d20b0176)
d20b0177)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d20b0178
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d20b0179
d20b0180)
d20b0181))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0182
d20b0183)))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d20b0184
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-55296⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-55296⟩⟩) .angle
d20b0185
d20b0186)
d20b0187)
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-55296,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .angle
d20b0188
d20b0189)
d20b0190))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d20b0191
d20b0192)
d20b0193))
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d20b0194
d20b0195)
d20b0196))
d20b0197))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-98304,-73728⟩⟩) .realPart
d20b0198
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d20b0199
d20b0200)
d20b0201))
d20b0202)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .imagPart
d20b0203
(covered_split (b := ⟨64,96,⟨61440,73728⟩,⟨-73728,-49152⟩⟩) .angle
d20b0204
d20b0205))
d20b0206)
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
d20b0207
d20b0208)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d20b0209
d20b0210)
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d20b0211
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-36864⟩⟩) .angle
d20b0212
d20b0213)
d20b0214))
d20b0215)
d20b0216)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d20b0217
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
d20b0218
d20b0219)
d20b0220))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d20b0221
d20b0222))
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-36864,-24576⟩⟩) .imagPart
d20b0223
(covered_split (b := ⟨0,32,⟨79872,86016⟩,⟨-36864,-24576⟩⟩) .angle
d20b0224
d20b0225)))
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
d20b0226
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .realPart
d20b0227
d20b0228)
d20b0229))
d20b0230))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .angle
d20b0231
d20b0232)
d20b0233))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d20b0234
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
d20b0235
d20b0236))
d20b0237)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d20b0238
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
d20b0239
d20b0240)
d20b0241)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d20b0242
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d20b0243
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d20b0244
d20b0245)
d20b0246)))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d20b0247
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .imagPart
d20b0248
d20b0249))
d20b0250)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d20b0251
d20b0252)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,49152⟩⟩) .imagPart
d20b0253
d20b0254)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d20b0255
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
d20b0256
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d20b0257
d20b0258)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
d20b0259
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .realPart
d20b0260
d20b0261)))))))

end EHP.Certificates.QuinticDisk

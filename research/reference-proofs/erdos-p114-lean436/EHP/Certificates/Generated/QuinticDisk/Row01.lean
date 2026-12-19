module

public import EHP.Certificates.Generated.QuinticDisk.Row01.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group11
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group12
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group13
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group14
public import EHP.Certificates.Generated.QuinticDisk.Row01.Group15

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row01 : Covered 1 136 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
d01b0000
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-49152,-24576⟩⟩) .angle
d01b0001
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-49152,-24576⟩⟩) .imagPart
d01b0002
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-49152,-24576⟩⟩) .imagPart
d01b0003
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-49152,-24576⟩⟩) .realPart
d01b0004
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-36864,-24576⟩⟩) .imagPart
d01b0005
d01b0006)))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-24576,0⟩⟩) .imagPart
d01b0007
(covered_split (b := ⟨0,128,⟨-49152,0⟩,⟨-24576,0⟩⟩) .imagPart
d01b0008
(covered_split (b := ⟨0,128,⟨-24576,0⟩,⟨-24576,0⟩⟩) .angle
d01b0009
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-24576,0⟩⟩) .imagPart
d01b0010
d01b0011))))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d01b0012
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨24576,49152⟩⟩) .imagPart
d01b0013
(covered_split (b := ⟨0,1,⟨-73728,-49152⟩,⟨24576,49152⟩⟩) .imagPart
d01b0014
d01b0015)))
d01b0016)
(covered_split (b := ⟨1,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0017
(covered_split (b := ⟨1,2,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0018
d01b0019)))
(covered_split (b := ⟨2,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0020
(covered_split (b := ⟨2,4,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨2,4,⟨-73728,-61440⟩,⟨0,98304⟩⟩) .imagPart
d01b0021
d01b0022)
d01b0023)))
(covered_split (b := ⟨4,8,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0024
(covered_split (b := ⟨4,8,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨4,8,⟨-73728,-61440⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨4,8,⟨-73728,-67584⟩,⟨0,98304⟩⟩) .angle
d01b0025
d01b0026)
d01b0027)
d01b0028)))
(covered_split (b := ⟨8,16,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0029
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-73728,-61440⟩,⟨0,98304⟩⟩) .imagPart
d01b0030
d01b0031)
(covered_split (b := ⟨8,16,⟨-61440,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0032
d01b0033))))
(covered_split (b := ⟨0,16,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨-49152,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-49152,-24576⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-49152,-24576⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-49152,-24576⟩,⟨0,49152⟩⟩) .angle
d01b0034
d01b0035)
d01b0036)
d01b0037)
d01b0038)
d01b0039)
(covered_split (b := ⟨8,16,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
d01b0040
d01b0041)
d01b0042)))
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0043
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0044
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨0,98304⟩⟩) .imagPart
d01b0045
d01b0046)))
(covered_split (b := ⟨16,32,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .imagPart
d01b0047
(covered_split (b := ⟨16,32,⟨-43008,-36864⟩,⟨0,98304⟩⟩) .realPart
d01b0048
d01b0049))
(covered_split (b := ⟨16,32,⟨-36864,-24576⟩,⟨0,98304⟩⟩) .imagPart
d01b0050
d01b0051))
(covered_split (b := ⟨16,32,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-24576,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-24576,-12288⟩,⟨0,49152⟩⟩) .imagPart
d01b0052
d01b0053)
d01b0054)
d01b0055))))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
d01b0056
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .realPart
d01b0057
d01b0058)
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,49152⟩⟩) .realPart
d01b0059
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-36864,-24576⟩,⟨24576,49152⟩⟩) .imagPart
d01b0060
d01b0061)
d01b0062))
d01b0063))
(covered_split (b := ⟨32,64,⟨-24576,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-24576,-12288⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-24576,-12288⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-24576,-18432⟩,⟨0,49152⟩⟩) .realPart
d01b0064
(covered_split (b := ⟨32,64,⟨-24576,-18432⟩,⟨24576,49152⟩⟩) .angle
d01b0065
d01b0066))
(covered_split (b := ⟨32,64,⟨-18432,-12288⟩,⟨0,49152⟩⟩) .realPart
d01b0067
d01b0068))
d01b0069)
d01b0070))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
d01b0071
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,49152⟩⟩) .imagPart
d01b0072
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-24576,-12288⟩,⟨0,49152⟩⟩) .realPart
d01b0073
(covered_split (b := ⟨64,128,⟨-24576,-12288⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-24576,-12288⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-24576,-18432⟩,⟨24576,49152⟩⟩) .angle
d01b0074
d01b0075)
(covered_split (b := ⟨64,96,⟨-18432,-12288⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-18432,-12288⟩,⟨24576,36864⟩⟩) .angle
d01b0076
d01b0077)
d01b0078))
d01b0079))
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨0,24576⟩⟩) .realPart
d01b0080
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨12288,24576⟩⟩) .angle
d01b0081
d01b0082))
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨24576,49152⟩⟩) .angle
d01b0083
(covered_split (b := ⟨96,128,⟨-12288,0⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-12288,0⟩,⟨24576,36864⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-12288,-6144⟩,⟨24576,36864⟩⟩) .angle
d01b0084
d01b0085)
d01b0086)
d01b0087)))))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
d01b0088
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .angle
d01b0089
d01b0090))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
d01b0091
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-49152,0⟩⟩) .realPart
d01b0092
d01b0093)
d01b0094))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
d01b0095
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨-49152,0⟩⟩) .imagPart
d01b0096
d01b0097)
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .imagPart
d01b0098
d01b0099)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d01b0100
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
d01b0101
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d01b0102
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
d01b0103
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨-24576,0⟩⟩) .angle
d01b0104
(covered_split (b := ⟨112,128,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d01b0105
d01b0106))))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d01b0107
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨0,24576⟩⟩) .realPart
d01b0108
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨24576,49152⟩,⟨12288,24576⟩⟩) .realPart
d01b0109
(covered_split (b := ⟨0,16,⟨24576,49152⟩,⟨18432,24576⟩⟩) .imagPart
d01b0110
d01b0111))
(covered_split (b := ⟨16,32,⟨24576,49152⟩,⟨12288,24576⟩⟩) .imagPart
d01b0112
d01b0113)))
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨24576,49152⟩,⟨24576,49152⟩⟩) .imagPart
d01b0114
(covered_split (b := ⟨0,16,⟨36864,49152⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨36864,49152⟩,⟨24576,36864⟩⟩) .angle
d01b0115
d01b0116)
d01b0117))
d01b0118)))
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d01b0119
(covered_split (b := ⟨32,64,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨24576,49152⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0120
(covered_split (b := ⟨32,48,⟨36864,49152⟩,⟨0,24576⟩⟩) .realPart
d01b0121
(covered_split (b := ⟨32,48,⟨36864,49152⟩,⟨12288,24576⟩⟩) .angle
d01b0122
d01b0123)))
(covered_split (b := ⟨48,64,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0124
(covered_split (b := ⟨48,64,⟨36864,49152⟩,⟨0,24576⟩⟩) .realPart
d01b0125
d01b0126)))
d01b0127)))
d01b0128)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d01b0129
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨49152,61440⟩,⟨24576,36864⟩⟩) .realPart
d01b0130
d01b0131)
(covered_split (b := ⟨8,16,⟨49152,61440⟩,⟨24576,36864⟩⟩) .imagPart
d01b0132
d01b0133))
d01b0134)
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨24576,36864⟩⟩) .realPart
d01b0135
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨30720,36864⟩⟩) .imagPart
d01b0136
d01b0137))
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨36864,49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨61440,73728⟩,⟨36864,49152⟩⟩) .imagPart
d01b0138
(covered_split (b := ⟨0,8,⟨67584,73728⟩,⟨36864,49152⟩⟩) .realPart
d01b0139
d01b0140))
(covered_split (b := ⟨8,16,⟨61440,73728⟩,⟨36864,49152⟩⟩) .imagPart
d01b0141
d01b0142))))
(covered_split (b := ⟨16,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨49152,61440⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨49152,61440⟩,⟨24576,36864⟩⟩) .angle
d01b0143
d01b0144)
d01b0145)
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨61440,73728⟩,⟨24576,36864⟩⟩) .realPart
d01b0146
(covered_split (b := ⟨16,24,⟨61440,73728⟩,⟨30720,36864⟩⟩) .imagPart
d01b0147
d01b0148))
(covered_split (b := ⟨24,32,⟨61440,73728⟩,⟨24576,36864⟩⟩) .imagPart
d01b0149
d01b0150))
d01b0151))))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
d01b0152
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,98304⟩,⟨24576,49152⟩⟩) .realPart
d01b0153
(covered_split (b := ⟨0,16,⟨73728,98304⟩,⟨36864,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨36864,49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨73728,86016⟩,⟨36864,49152⟩⟩) .realPart
d01b0154
(covered_split (b := ⟨0,8,⟨73728,86016⟩,⟨43008,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨73728,79872⟩,⟨43008,49152⟩⟩) .angle
d01b0155
d01b0156)
d01b0157))
(covered_split (b := ⟨8,16,⟨73728,86016⟩,⟨36864,49152⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨73728,79872⟩,⟨36864,49152⟩⟩) .realPart
d01b0158
d01b0159)
(covered_split (b := ⟨8,16,⟨79872,86016⟩,⟨36864,49152⟩⟩) .realPart
d01b0160
d01b0161)))
d01b0162))
(covered_split (b := ⟨16,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨24576,36864⟩⟩) .realPart
d01b0163
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨30720,36864⟩⟩) .angle
d01b0164
(covered_split (b := ⟨24,32,⟨73728,86016⟩,⟨30720,36864⟩⟩) .imagPart
d01b0165
d01b0166)))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨36864,49152⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨73728,86016⟩,⟨36864,49152⟩⟩) .imagPart
d01b0167
(covered_split (b := ⟨16,24,⟨79872,86016⟩,⟨36864,49152⟩⟩) .realPart
(covered_split (b := ⟨16,24,⟨79872,86016⟩,⟨36864,43008⟩⟩) .realPart
d01b0168
d01b0169)
d01b0170))
(covered_split (b := ⟨24,32,⟨73728,86016⟩,⟨36864,49152⟩⟩) .imagPart
d01b0171
(covered_split (b := ⟨24,32,⟨79872,86016⟩,⟨36864,49152⟩⟩) .realPart
(covered_split (b := ⟨24,32,⟨79872,86016⟩,⟨36864,43008⟩⟩) .angle
d01b0172
d01b0173)
d01b0174))))
d01b0175))))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨49152,73728⟩,⟨0,24576⟩⟩) .realPart
d01b0176
(covered_split (b := ⟨32,48,⟨49152,73728⟩,⟨12288,24576⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨49152,61440⟩,⟨12288,24576⟩⟩) .realPart
d01b0177
(covered_split (b := ⟨32,48,⟨49152,61440⟩,⟨18432,24576⟩⟩) .angle
d01b0178
d01b0179))
d01b0180))
(covered_split (b := ⟨48,64,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨49152,61440⟩,⟨0,24576⟩⟩) .realPart
d01b0181
(covered_split (b := ⟨48,64,⟨49152,61440⟩,⟨12288,24576⟩⟩) .angle
d01b0182
d01b0183))
(covered_split (b := ⟨48,64,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
d01b0184
(covered_split (b := ⟨48,64,⟨61440,73728⟩,⟨12288,24576⟩⟩) .angle
d01b0185
(covered_split (b := ⟨56,64,⟨61440,73728⟩,⟨12288,24576⟩⟩) .imagPart
d01b0186
d01b0187)))))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d01b0188
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨32,40,⟨61440,73728⟩,⟨24576,36864⟩⟩) .imagPart
d01b0189
d01b0190)
(covered_split (b := ⟨40,48,⟨61440,73728⟩,⟨24576,36864⟩⟩) .imagPart
d01b0191
d01b0192))
d01b0193))
d01b0194))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d01b0195
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨12288,24576⟩⟩) .angle
d01b0196
(covered_split (b := ⟨48,64,⟨73728,98304⟩,⟨12288,24576⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨12288,24576⟩⟩) .realPart
d01b0197
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨18432,24576⟩⟩) .angle
d01b0198
(covered_split (b := ⟨56,64,⟨73728,86016⟩,⟨18432,24576⟩⟩) .imagPart
d01b0199
d01b0200)))
d01b0201)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨32,40,⟨73728,86016⟩,⟨24576,36864⟩⟩) .imagPart
(covered_split (b := ⟨32,40,⟨73728,79872⟩,⟨24576,36864⟩⟩) .realPart
d01b0202
d01b0203)
(covered_split (b := ⟨32,40,⟨79872,86016⟩,⟨24576,36864⟩⟩) .realPart
d01b0204
(covered_split (b := ⟨32,40,⟨79872,86016⟩,⟨30720,36864⟩⟩) .angle
d01b0205
d01b0206)))
(covered_split (b := ⟨40,48,⟨73728,86016⟩,⟨24576,36864⟩⟩) .imagPart
d01b0207
(covered_split (b := ⟨40,48,⟨79872,86016⟩,⟨24576,36864⟩⟩) .realPart
d01b0208
d01b0209)))
d01b0210)
(covered_split (b := ⟨32,48,⟨86016,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨86016,92160⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨86016,92160⟩,⟨24576,36864⟩⟩) .realPart
d01b0211
(covered_split (b := ⟨32,48,⟨86016,92160⟩,⟨30720,36864⟩⟩) .angle
d01b0212
d01b0213))
d01b0214)
d01b0215))
(covered_split (b := ⟨48,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨48,56,⟨73728,86016⟩,⟨24576,36864⟩⟩) .imagPart
d01b0216
(covered_split (b := ⟨48,56,⟨79872,86016⟩,⟨24576,36864⟩⟩) .realPart
d01b0217
d01b0218))
d01b0219)
d01b0220)
(covered_split (b := ⟨48,64,⟨86016,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨86016,92160⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨86016,92160⟩,⟨24576,36864⟩⟩) .angle
(covered_split (b := ⟨48,56,⟨86016,92160⟩,⟨24576,36864⟩⟩) .realPart
d01b0221
d01b0222)
(covered_split (b := ⟨56,64,⟨86016,92160⟩,⟨24576,36864⟩⟩) .realPart
(covered_split (b := ⟨56,64,⟨86016,92160⟩,⟨24576,30720⟩⟩) .angle
d01b0223
d01b0224)
d01b0225))
d01b0226)
d01b0227))))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d01b0228
d01b0229)
d01b0230)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d01b0231
(covered_split (b := ⟨64,96,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨24576,49152⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0232
d01b0233)
(covered_split (b := ⟨80,96,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0234
d01b0235))
d01b0236))
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d01b0237
(covered_split (b := ⟨96,128,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨24576,49152⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0238
d01b0239)
(covered_split (b := ⟨112,128,⟨24576,49152⟩,⟨0,24576⟩⟩) .imagPart
d01b0240
d01b0241))
d01b0242)))
d01b0243)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨64,80,⟨49152,61440⟩,⟨0,24576⟩⟩) .realPart
d01b0244
(covered_split (b := ⟨64,80,⟨49152,61440⟩,⟨12288,24576⟩⟩) .angle
d01b0245
d01b0246))
(covered_split (b := ⟨64,80,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
d01b0247
(covered_split (b := ⟨64,80,⟨61440,73728⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨64,72,⟨61440,73728⟩,⟨12288,24576⟩⟩) .imagPart
d01b0248
d01b0249)
(covered_split (b := ⟨72,80,⟨61440,73728⟩,⟨12288,24576⟩⟩) .imagPart
d01b0250
d01b0251))))
(covered_split (b := ⟨80,96,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨80,96,⟨49152,61440⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨80,96,⟨49152,61440⟩,⟨0,12288⟩⟩) .angle
d01b0252
d01b0253)
d01b0254)
(covered_split (b := ⟨80,96,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨80,96,⟨61440,73728⟩,⟨0,12288⟩⟩) .realPart
d01b0255
(covered_split (b := ⟨80,96,⟨61440,73728⟩,⟨6144,12288⟩⟩) .angle
d01b0256
d01b0257))
(covered_split (b := ⟨80,96,⟨61440,73728⟩,⟨12288,24576⟩⟩) .angle
d01b0258
d01b0259))))
d01b0260)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨64,80,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
d01b0261
(covered_split (b := ⟨64,80,⟨73728,86016⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨64,72,⟨73728,86016⟩,⟨12288,24576⟩⟩) .imagPart
d01b0262
d01b0263)
(covered_split (b := ⟨72,80,⟨73728,86016⟩,⟨12288,24576⟩⟩) .imagPart
d01b0264
(covered_split (b := ⟨72,80,⟨79872,86016⟩,⟨12288,24576⟩⟩) .realPart
d01b0265
d01b0266))))
(covered_split (b := ⟨64,80,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
d01b0267
(covered_split (b := ⟨64,80,⟨86016,98304⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨64,72,⟨86016,98304⟩,⟨12288,24576⟩⟩) .realPart
d01b0268
(covered_split (b := ⟨64,72,⟨86016,98304⟩,⟨18432,24576⟩⟩) .imagPart
d01b0269
d01b0270))
(covered_split (b := ⟨72,80,⟨86016,98304⟩,⟨12288,24576⟩⟩) .imagPart
(covered_split (b := ⟨72,80,⟨86016,92160⟩,⟨12288,24576⟩⟩) .realPart
d01b0271
d01b0272)
d01b0273))))
(covered_split (b := ⟨80,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨0,12288⟩⟩) .realPart
d01b0274
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨6144,12288⟩⟩) .angle
d01b0275
d01b0276))
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨80,88,⟨73728,86016⟩,⟨12288,24576⟩⟩) .imagPart
d01b0277
d01b0278)
(covered_split (b := ⟨88,96,⟨73728,86016⟩,⟨12288,24576⟩⟩) .imagPart
d01b0279
d01b0280)))
(covered_split (b := ⟨80,96,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
d01b0281
(covered_split (b := ⟨80,96,⟨86016,98304⟩,⟨12288,24576⟩⟩) .angle
(covered_split (b := ⟨80,88,⟨86016,98304⟩,⟨12288,24576⟩⟩) .imagPart
(covered_split (b := ⟨80,88,⟨86016,92160⟩,⟨12288,24576⟩⟩) .realPart
d01b0282
d01b0283)
d01b0284)
(covered_split (b := ⟨88,96,⟨86016,98304⟩,⟨12288,24576⟩⟩) .imagPart
d01b0285
d01b0286)))))
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
d01b0287
d01b0288)))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨96,112,⟨49152,61440⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨96,112,⟨49152,61440⟩,⟨0,12288⟩⟩) .angle
d01b0289
d01b0290)
d01b0291)
(covered_split (b := ⟨96,112,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨96,112,⟨61440,73728⟩,⟨0,12288⟩⟩) .angle
d01b0292
(covered_split (b := ⟨104,112,⟨61440,73728⟩,⟨0,12288⟩⟩) .imagPart
d01b0293
d01b0294))
d01b0295))
(covered_split (b := ⟨112,128,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨112,128,⟨49152,61440⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨112,128,⟨49152,61440⟩,⟨0,12288⟩⟩) .angle
d01b0296
d01b0297)
d01b0298)
(covered_split (b := ⟨112,128,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨112,128,⟨61440,73728⟩,⟨0,12288⟩⟩) .angle
(covered_split (b := ⟨112,120,⟨61440,73728⟩,⟨0,12288⟩⟩) .imagPart
d01b0299
d01b0300)
d01b0301)
d01b0302)))
d01b0303)
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨96,112,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨96,112,⟨73728,86016⟩,⟨0,12288⟩⟩) .angle
(covered_split (b := ⟨96,104,⟨73728,86016⟩,⟨0,12288⟩⟩) .imagPart
d01b0304
d01b0305)
(covered_split (b := ⟨104,112,⟨73728,86016⟩,⟨0,12288⟩⟩) .imagPart
d01b0306
(covered_split (b := ⟨104,112,⟨79872,86016⟩,⟨0,12288⟩⟩) .realPart
d01b0307
d01b0308)))
d01b0309)
(covered_split (b := ⟨96,112,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨96,112,⟨86016,98304⟩,⟨0,12288⟩⟩) .angle
(covered_split (b := ⟨96,104,⟨86016,98304⟩,⟨0,12288⟩⟩) .imagPart
d01b0310
d01b0311)
(covered_split (b := ⟨104,112,⟨86016,98304⟩,⟨0,12288⟩⟩) .imagPart
(covered_split (b := ⟨104,112,⟨86016,92160⟩,⟨0,12288⟩⟩) .realPart
d01b0312
d01b0313)
d01b0314))
d01b0315))
(covered_split (b := ⟨112,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨112,128,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨112,128,⟨73728,86016⟩,⟨0,12288⟩⟩) .angle
(covered_split (b := ⟨112,120,⟨73728,86016⟩,⟨0,12288⟩⟩) .imagPart
d01b0316
d01b0317)
d01b0318)
d01b0319)
(covered_split (b := ⟨112,128,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨112,128,⟨86016,98304⟩,⟨0,12288⟩⟩) .angle
(covered_split (b := ⟨112,120,⟨86016,98304⟩,⟨0,12288⟩⟩) .imagPart
d01b0320
d01b0321)
(covered_split (b := ⟨120,128,⟨86016,98304⟩,⟨0,12288⟩⟩) .imagPart
d01b0322
d01b0323))
d01b0324)))
d01b0325)))
d01b0326)))))

end EHP.Certificates.QuinticDisk

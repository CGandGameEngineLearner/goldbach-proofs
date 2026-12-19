module

public import EHP.Certificates.Generated.QuinticDisk.Row02.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row02.Group10

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row02 : Covered 2 226 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .angle
d02b0000
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d02b0001
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
d02b0002
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d02b0003
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .angle
d02b0004
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d02b0005
d02b0006))))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d02b0007
(covered_split (b := ⟨0,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,-24576⟩⟩) .realPart
d02b0008
d02b0009)
d02b0010)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d02b0011
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-49152,-24576⟩⟩) .imagPart
d02b0012
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-12288,0⟩,⟨-49152,-36864⟩⟩) .angle
d02b0013
d02b0014)
d02b0015))
d02b0016)))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d02b0017
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨24576,49152⟩⟩) .realPart
d02b0018
(covered_split (b := ⟨0,1,⟨-98304,-49152⟩,⟨36864,49152⟩⟩) .imagPart
d02b0019
d02b0020)))
d02b0021)
(covered_split (b := ⟨1,2,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0022
d02b0023))
(covered_split (b := ⟨2,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0024
d02b0025))
(covered_split (b := ⟨4,8,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0026
(covered_split (b := ⟨4,8,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0027
d02b0028)))
(covered_split (b := ⟨0,8,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,4,⟨-49152,0⟩,⟨0,49152⟩⟩) .realPart
d02b0029
d02b0030)
d02b0031)
d02b0032))
(covered_split (b := ⟨8,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0033
(covered_split (b := ⟨8,16,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0034
d02b0035))
(covered_split (b := ⟨8,16,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
d02b0036
d02b0037)))
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d02b0038
(covered_split (b := ⟨16,32,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨0,98304⟩⟩) .realPart
d02b0039
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨-73728,-61440⟩,⟨49152,73728⟩⟩) .angle
d02b0040
d02b0041)
d02b0042))
(covered_split (b := ⟨16,32,⟨-61440,-49152⟩,⟨0,98304⟩⟩) .angle
d02b0043
d02b0044)))
(covered_split (b := ⟨16,32,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .imagPart
d02b0045
d02b0046)
d02b0047)
d02b0048)))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d02b0049
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d02b0050
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨-73728,-61440⟩,⟨49152,98304⟩⟩) .realPart
d02b0051
d02b0052)
(covered_split (b := ⟨32,48,⟨-61440,-49152⟩,⟨49152,98304⟩⟩) .angle
d02b0053
d02b0054))
(covered_split (b := ⟨48,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d02b0055
(covered_split (b := ⟨48,64,⟨-61440,-49152⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨-61440,-49152⟩,⟨49152,73728⟩⟩) .imagPart
d02b0056
d02b0057)
d02b0058)))))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨0,98304⟩⟩) .realPart
d02b0059
(covered_split (b := ⟨32,64,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
d02b0060
(covered_split (b := ⟨48,64,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨-49152,-36864⟩,⟨49152,73728⟩⟩) .imagPart
d02b0061
d02b0062)
d02b0063)))
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨0,49152⟩⟩) .realPart
d02b0064
(covered_split (b := ⟨32,64,⟨-36864,-24576⟩,⟨24576,49152⟩⟩) .angle
d02b0065
d02b0066))
d02b0067))
(covered_split (b := ⟨32,64,⟨-24576,0⟩,⟨0,98304⟩⟩) .angle
d02b0068
(covered_split (b := ⟨48,64,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
d02b0069
d02b0070)))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d02b0071
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
d02b0072
d02b0073))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,-24576⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨0,49152⟩⟩) .realPart
d02b0074
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨24576,49152⟩⟩) .realPart
d02b0075
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨36864,49152⟩⟩) .imagPart
d02b0076
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨36864,49152⟩⟩) .angle
d02b0077
d02b0078))))
d02b0079)
(covered_split (b := ⟨64,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨64,80,⟨-49152,-36864⟩,⟨49152,73728⟩⟩) .imagPart
d02b0080
d02b0081)
d02b0082)
d02b0083)
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .angle
d02b0084
(covered_split (b := ⟨80,96,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .imagPart
d02b0085
d02b0086))
d02b0087))
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,73728⟩⟩) .imagPart
d02b0088
(covered_split (b := ⟨96,128,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨-36864,-24576⟩,⟨49152,73728⟩⟩) .realPart
d02b0089
d02b0090)
d02b0091))
d02b0092)))
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨0,49152⟩⟩) .realPart
d02b0093
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-24576,-12288⟩,⟨24576,49152⟩⟩) .imagPart
d02b0094
d02b0095)
d02b0096))
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨0,49152⟩⟩) .realPart
d02b0097
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨24576,49152⟩⟩) .realPart
d02b0098
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨36864,49152⟩⟩) .imagPart
d02b0099
d02b0100))
d02b0101)))
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .angle
d02b0102
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨49152,73728⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨49152,61440⟩⟩) .angle
d02b0103
d02b0104)
d02b0105)
d02b0106)
d02b0107)))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
d02b0108
d02b0109)
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-49152,0⟩⟩) .realPart
d02b0110
d02b0111)
d02b0112))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,24576⟩,⟨-98304,-49152⟩⟩) .realPart
d02b0113
d02b0114)
d02b0115)
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d02b0116
d02b0117))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d02b0118
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
d02b0119
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
d02b0120
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨-24576,0⟩⟩) .realPart
d02b0121
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨-12288,0⟩⟩) .imagPart
d02b0122
d02b0123)))
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
d02b0124
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨-24576,0⟩⟩) .realPart
d02b0125
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨-12288,0⟩⟩) .angle
d02b0126
(covered_split (b := ⟨112,128,⟨73728,98304⟩,⟨-12288,0⟩⟩) .imagPart
d02b0127
d02b0128)))))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d02b0129
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
d02b0130
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨24576,49152⟩⟩) .imagPart
d02b0131
(covered_split (b := ⟨0,32,⟨36864,49152⟩,⟨24576,49152⟩⟩) .realPart
d02b0132
d02b0133))))
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d02b0134
(covered_split (b := ⟨32,64,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨24576,49152⟩,⟨0,24576⟩⟩) .angle
d02b0135
d02b0136)
d02b0137)))
d02b0138)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d02b0139
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨24576,49152⟩⟩) .realPart
d02b0140
d02b0141)
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
d02b0142
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨36864,49152⟩⟩) .angle
d02b0143
d02b0144)))
(covered_split (b := ⟨16,32,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d02b0145
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨24576,36864⟩⟩) .realPart
d02b0146
d02b0147)
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨36864,49152⟩⟩) .imagPart
d02b0148
d02b0149)))))
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
d02b0150
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,98304⟩,⟨24576,49152⟩⟩) .realPart
d02b0151
(covered_split (b := ⟨0,16,⟨73728,98304⟩,⟨36864,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨36864,49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨36864,43008⟩⟩) .angle
d02b0152
d02b0153)
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨43008,49152⟩⟩) .angle
d02b0154
d02b0155))
d02b0156))
(covered_split (b := ⟨16,32,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨24576,36864⟩⟩) .realPart
d02b0157
d02b0158)
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨36864,49152⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨73728,86016⟩,⟨36864,49152⟩⟩) .imagPart
d02b0159
d02b0160)
(covered_split (b := ⟨24,32,⟨73728,86016⟩,⟨36864,49152⟩⟩) .imagPart
d02b0161
d02b0162)))
d02b0163))))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,24576⟩⟩) .realPart
d02b0164
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨12288,24576⟩⟩) .angle
d02b0165
(covered_split (b := ⟨48,64,⟨49152,73728⟩,⟨12288,24576⟩⟩) .imagPart
d02b0166
d02b0167)))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d02b0168
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨24576,49152⟩⟩) .realPart
d02b0169
d02b0170))
(covered_split (b := ⟨48,64,⟨49152,73728⟩,⟨24576,49152⟩⟩) .imagPart
d02b0171
(covered_split (b := ⟨48,64,⟨61440,73728⟩,⟨24576,49152⟩⟩) .imagPart
d02b0172
d02b0173))))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d02b0174
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨12288,24576⟩⟩) .angle
d02b0175
(covered_split (b := ⟨48,64,⟨73728,98304⟩,⟨12288,24576⟩⟩) .imagPart
d02b0176
d02b0177)))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨24576,36864⟩⟩) .realPart
d02b0178
d02b0179)
d02b0180)
(covered_split (b := ⟨32,48,⟨86016,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨86016,92160⟩,⟨24576,49152⟩⟩) .realPart
d02b0181
d02b0182)
d02b0183))
(covered_split (b := ⟨48,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨24576,36864⟩⟩) .angle
d02b0184
d02b0185)
d02b0186)
(covered_split (b := ⟨48,64,⟨86016,98304⟩,⟨24576,49152⟩⟩) .imagPart
(covered_split (b := ⟨48,64,⟨86016,92160⟩,⟨24576,49152⟩⟩) .realPart
d02b0187
d02b0188)
d02b0189))))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d02b0190
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨49152,73728⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨49152,61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨49152,61440⟩⟩) .imagPart
d02b0191
d02b0192)
d02b0193)
d02b0194)
d02b0195)
d02b0196))
d02b0197)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d02b0198
(covered_split (b := ⟨64,96,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
d02b0199
d02b0200))
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d02b0201
d02b0202))
d02b0203)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
d02b0204
(covered_split (b := ⟨64,80,⟨61440,73728⟩,⟨0,24576⟩⟩) .realPart
d02b0205
d02b0206))
(covered_split (b := ⟨80,96,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
d02b0207
d02b0208))
d02b0209)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d02b0210
(covered_split (b := ⟨64,80,⟨73728,98304⟩,⟨12288,24576⟩⟩) .imagPart
(covered_split (b := ⟨64,80,⟨73728,86016⟩,⟨12288,24576⟩⟩) .angle
d02b0211
d02b0212)
(covered_split (b := ⟨64,80,⟨86016,98304⟩,⟨12288,24576⟩⟩) .realPart
d02b0213
d02b0214)))
(covered_split (b := ⟨80,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
d02b0215
(covered_split (b := ⟨80,96,⟨73728,86016⟩,⟨12288,24576⟩⟩) .angle
d02b0216
d02b0217))
(covered_split (b := ⟨80,96,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
d02b0218
(covered_split (b := ⟨80,96,⟨86016,98304⟩,⟨12288,24576⟩⟩) .angle
d02b0219
d02b0220))))
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
(covered_split (b := ⟨64,80,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
d02b0221
d02b0222)
d02b0223)))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨49152,73728⟩,⟨0,24576⟩⟩) .imagPart
d02b0224
d02b0225)
d02b0226)
d02b0227)
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
(covered_split (b := ⟨96,112,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
(covered_split (b := ⟨96,112,⟨73728,86016⟩,⟨0,24576⟩⟩) .realPart
(covered_split (b := ⟨96,112,⟨73728,86016⟩,⟨0,12288⟩⟩) .angle
d02b0228
d02b0229)
d02b0230)
(covered_split (b := ⟨96,112,⟨86016,98304⟩,⟨0,24576⟩⟩) .realPart
d02b0231
d02b0232))
(covered_split (b := ⟨112,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .imagPart
d02b0233
d02b0234))
d02b0235)))
d02b0236)))))

end EHP.Certificates.QuinticDisk

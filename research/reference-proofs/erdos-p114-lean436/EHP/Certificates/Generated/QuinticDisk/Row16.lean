module

public import EHP.Certificates.Generated.QuinticDisk.Row16.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group05
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group06
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group07
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group08
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group09
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group10
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group11
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group12
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group13
public import EHP.Certificates.Generated.QuinticDisk.Row16.Group14

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row16 : Covered 16 783 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-98304,-49152⟩⟩) .realPart
d16b0000
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-73728,-49152⟩⟩) .realPart
d16b0001
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0002
(covered_split (b := ⟨0,32,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-86016,-73728⟩,⟨-61440,-49152⟩⟩) .realPart
d16b0003
d16b0004)
d16b0005)
d16b0006)
d16b0007)
d16b0008)))
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-73728,-61440⟩⟩) .angle
d16b0009
d16b0010)
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0011
d16b0012)
d16b0013))
d16b0014)))
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,-73728⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,4,⟨-98304,-86016⟩,⟨-49152,-24576⟩⟩) .imagPart
d16b0015
(covered_split (b := ⟨0,4,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-92160,-86016⟩,⟨-49152,-24576⟩⟩) .realPart
d16b0016
d16b0017)
d16b0018))
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,4,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-86016,-73728⟩,⟨-49152,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,2,⟨-86016,-79872⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,1,⟨-86016,-79872⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,1,⟨-86016,-79872⟩,⟨-49152,-43008⟩⟩) .imagPart
d16b0019
d16b0020)
d16b0021)
d16b0022)
d16b0023)
d16b0024)
d16b0025))
d16b0026)
d16b0027)
(covered_split (b := ⟨0,16,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-73728⟩,⟨-24576,0⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,-86016⟩,⟨-24576,0⟩⟩) .angle
d16b0028
d16b0029)
d16b0030)
d16b0031)
d16b0032))
d16b0033)
(covered_split (b := ⟨0,32,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-73728,-49152⟩,⟨-49152,-24576⟩⟩) .imagPart
d16b0034
d16b0035)
d16b0036)
d16b0037)
d16b0038)))
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d16b0039
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨-49152,0⟩⟩) .imagPart
d16b0040
d16b0041)))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-98304,-73728⟩⟩) .realPart
d16b0042
d16b0043)
d16b0044)
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-49152,-24576⟩,⟨-73728,-49152⟩⟩) .angle
d16b0045
d16b0046)
d16b0047))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d16b0048
d16b0049))
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-49152,-24576⟩,⟨-49152,0⟩⟩) .angle
d16b0050
d16b0051)
d16b0052)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d16b0053
d16b0054)
(covered_split (b := ⟨96,128,⟨-98304,-49152⟩,⟨-98304,0⟩⟩) .realPart
d16b0055
d16b0056))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d16b0057
d16b0058)
d16b0059)
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨-98304,0⟩⟩) .realPart
d16b0060
d16b0061)
d16b0062))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨-98304,-73728⟩,⟨0,49152⟩⟩) .angle
d16b0063
d16b0064)
d16b0065)
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .imagPart
d16b0066
d16b0067))
d16b0068)
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
d16b0069
d16b0070)
d16b0071))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨49152,73728⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d16b0072
d16b0073)
d16b0074)
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨49152,73728⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨49152,73728⟩⟩) .angle
d16b0075
d16b0076)
d16b0077))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d16b0078
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-49152,0⟩,⟨73728,98304⟩⟩) .realPart
d16b0079
d16b0080)
d16b0081))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨73728,98304⟩⟩) .imagPart
d16b0082
d16b0083)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-73728⟩⟩) .imagPart
d16b0084
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-98304,-73728⟩⟩) .realPart
d16b0085
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-86016,-73728⟩⟩) .angle
d16b0086
d16b0087)))
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-73728,-49152⟩⟩) .imagPart
d16b0088
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨24576,49152⟩,⟨-73728,-61440⟩⟩) .imagPart
d16b0089
d16b0090)
d16b0091)
d16b0092)))
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d16b0093
d16b0094)
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d16b0095
d16b0096)))
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-98304,-73728⟩⟩) .realPart
d16b0097
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-86016,-73728⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,61440⟩,⟨-86016,-73728⟩⟩) .angle
d16b0098
d16b0099)
d16b0100)
d16b0101))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-73728,-61440⟩⟩) .angle
d16b0102
d16b0103)
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-73728,-61440⟩⟩) .realPart
d16b0104
d16b0105)
d16b0106))
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,61440⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨49152,61440⟩,⟨-61440,-49152⟩⟩) .realPart
d16b0107
d16b0108)
d16b0109)
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-61440,-55296⟩⟩) .imagPart
d16b0110
(covered_split (b := ⟨0,16,⟨67584,73728⟩,⟨-61440,-55296⟩⟩) .angle
d16b0111
d16b0112))
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-55296,-49152⟩⟩) .imagPart
d16b0113
(covered_split (b := ⟨0,16,⟨67584,73728⟩,⟨-55296,-49152⟩⟩) .angle
d16b0114
d16b0115)))
(covered_split (b := ⟨16,32,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0116
(covered_split (b := ⟨16,32,⟨67584,73728⟩,⟨-61440,-49152⟩⟩) .realPart
d16b0117
(covered_split (b := ⟨16,32,⟨67584,73728⟩,⟨-55296,-49152⟩⟩) .angle
d16b0118
d16b0119))))))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d16b0120
d16b0121)
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0122
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0123
d16b0124)
d16b0125))))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .realPart
d16b0126
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-61440,-55296⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-61440,-55296⟩⟩) .angle
d16b0127
d16b0128)
d16b0129)
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-55296,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨73728,76800⟩,⟨-55296,-49152⟩⟩) .realPart
d16b0130
d16b0131)
(covered_split (b := ⟨0,8,⟨76800,79872⟩,⟨-55296,-49152⟩⟩) .realPart
d16b0132
(covered_split (b := ⟨0,8,⟨76800,79872⟩,⟨-52224,-49152⟩⟩) .angle
d16b0133
d16b0134)))
(covered_split (b := ⟨8,16,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .imagPart
d16b0135
d16b0136))
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-55296,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨79872,82944⟩,⟨-55296,-49152⟩⟩) .realPart
d16b0137
(covered_split (b := ⟨0,16,⟨79872,82944⟩,⟨-52224,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨79872,81408⟩,⟨-52224,-49152⟩⟩) .angle
d16b0138
d16b0139)
d16b0140))
d16b0141)))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d16b0142
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨73728,79872⟩,⟨-55296,-49152⟩⟩) .imagPart
d16b0143
d16b0144)
d16b0145))
d16b0146))
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,79872⟩,⟨-61440,-49152⟩⟩) .realPart
d16b0147
d16b0148)
d16b0149)
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0150
d16b0151)))
d16b0152))))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,-49152⟩⟩) .realPart
d16b0153
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-73728,-61440⟩⟩) .imagPart
d16b0154
d16b0155)
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨-61440,-49152⟩⟩) .imagPart
d16b0156
(covered_split (b := ⟨64,96,⟨61440,73728⟩,⟨-61440,-49152⟩⟩) .angle
d16b0157
d16b0158)))
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨73728,86016⟩,⟨-73728,-49152⟩⟩) .realPart
d16b0159
(covered_split (b := ⟨64,96,⟨73728,86016⟩,⟨-61440,-49152⟩⟩) .angle
d16b0160
d16b0161))
d16b0162))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-73728,-49152⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨-73728,-49152⟩⟩) .angle
d16b0163
d16b0164)
d16b0165)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨0,49152⟩,⟨-49152,0⟩⟩) .angle
d16b0166
d16b0167)
(covered_split (b := ⟨0,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d16b0168
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨61440,73728⟩,⟨-49152,-36864⟩⟩) .imagPart
d16b0169
(covered_split (b := ⟨0,16,⟨67584,73728⟩,⟨-49152,-36864⟩⟩) .realPart
d16b0170
d16b0171))
d16b0172)
d16b0173))
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨-49152,-24576⟩⟩) .imagPart
d16b0174
(covered_split (b := ⟨32,64,⟨61440,73728⟩,⟨-49152,-24576⟩⟩) .realPart
d16b0175
d16b0176)))
d16b0177)
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-49152,-43008⟩⟩) .imagPart
d16b0178
(covered_split (b := ⟨0,16,⟨76800,79872⟩,⟨-49152,-43008⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨76800,79872⟩,⟨-49152,-43008⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨76800,79872⟩,⟨-49152,-46080⟩⟩) .imagPart
d16b0179
d16b0180)
d16b0181)
(covered_split (b := ⟨8,16,⟨76800,79872⟩,⟨-49152,-43008⟩⟩) .realPart
d16b0182
d16b0183)))
(covered_split (b := ⟨0,16,⟨73728,79872⟩,⟨-43008,-36864⟩⟩) .imagPart
d16b0184
d16b0185))
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨79872,82944⟩,⟨-49152,-43008⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨79872,82944⟩,⟨-49152,-46080⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨79872,81408⟩,⟨-49152,-46080⟩⟩) .angle
d16b0186
d16b0187)
(covered_split (b := ⟨0,8,⟨81408,82944⟩,⟨-49152,-46080⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨81408,82944⟩,⟨-49152,-46080⟩⟩) .realPart
d16b0188
d16b0189)
d16b0190))
(covered_split (b := ⟨0,8,⟨79872,82944⟩,⟨-46080,-43008⟩⟩) .imagPart
d16b0191
(covered_split (b := ⟨0,8,⟨81408,82944⟩,⟨-46080,-43008⟩⟩) .angle
d16b0192
d16b0193)))
(covered_split (b := ⟨0,8,⟨82944,86016⟩,⟨-49152,-43008⟩⟩) .realPart
d16b0194
(covered_split (b := ⟨0,8,⟨82944,86016⟩,⟨-46080,-43008⟩⟩) .imagPart
(covered_split (b := ⟨0,8,⟨82944,84480⟩,⟨-46080,-43008⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨82944,84480⟩,⟨-46080,-43008⟩⟩) .realPart
d16b0195
d16b0196)
d16b0197)
d16b0198)))
(covered_split (b := ⟨8,16,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨79872,82944⟩,⟨-49152,-43008⟩⟩) .realPart
(covered_split (b := ⟨8,16,⟨79872,82944⟩,⟨-49152,-46080⟩⟩) .imagPart
d16b0199
d16b0200)
(covered_split (b := ⟨8,16,⟨79872,82944⟩,⟨-46080,-43008⟩⟩) .imagPart
d16b0201
d16b0202))
(covered_split (b := ⟨8,16,⟨82944,86016⟩,⟨-49152,-43008⟩⟩) .realPart
d16b0203
(covered_split (b := ⟨8,16,⟨82944,86016⟩,⟨-46080,-43008⟩⟩) .imagPart
(covered_split (b := ⟨8,16,⟨82944,84480⟩,⟨-46080,-43008⟩⟩) .angle
d16b0204
d16b0205)
d16b0206))))
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-43008,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨79872,82944⟩,⟨-43008,-36864⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨79872,82944⟩,⟨-43008,-36864⟩⟩) .realPart
d16b0207
d16b0208)
d16b0209)
(covered_split (b := ⟨0,16,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨82944,86016⟩,⟨-43008,-39936⟩⟩) .imagPart
d16b0210
(covered_split (b := ⟨0,8,⟨84480,86016⟩,⟨-43008,-39936⟩⟩) .angle
d16b0211
d16b0212))
(covered_split (b := ⟨0,8,⟨82944,86016⟩,⟨-39936,-36864⟩⟩) .imagPart
d16b0213
d16b0214))
(covered_split (b := ⟨8,16,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .realPart
(covered_split (b := ⟨8,16,⟨82944,86016⟩,⟨-43008,-39936⟩⟩) .imagPart
d16b0215
d16b0216)
d16b0217)))))
(covered_split (b := ⟨16,32,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨73728,79872⟩,⟨-49152,-43008⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨73728,79872⟩,⟨-49152,-43008⟩⟩) .imagPart
d16b0218
d16b0219)
d16b0220)
d16b0221)
(covered_split (b := ⟨16,32,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨16,32,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .imagPart
(covered_split (b := ⟨16,24,⟨79872,82944⟩,⟨-49152,-43008⟩⟩) .realPart
(covered_split (b := ⟨16,24,⟨79872,82944⟩,⟨-49152,-46080⟩⟩) .angle
d16b0222
d16b0223)
d16b0224)
d16b0225)
(covered_split (b := ⟨24,32,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .imagPart
(covered_split (b := ⟨24,32,⟨79872,82944⟩,⟨-49152,-43008⟩⟩) .realPart
d16b0226
d16b0227)
d16b0228))
(covered_split (b := ⟨16,32,⟨79872,86016⟩,⟨-43008,-36864⟩⟩) .imagPart
d16b0229
(covered_split (b := ⟨16,32,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .angle
(covered_split (b := ⟨16,24,⟨82944,86016⟩,⟨-43008,-36864⟩⟩) .realPart
d16b0230
d16b0231)
d16b0232)))))
(covered_split (b := ⟨0,32,⟨73728,86016⟩,⟨-36864,-24576⟩⟩) .imagPart
d16b0233
(covered_split (b := ⟨0,32,⟨79872,86016⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-36864,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨79872,86016⟩,⟨-36864,-30720⟩⟩) .imagPart
d16b0234
(covered_split (b := ⟨0,16,⟨82944,86016⟩,⟨-36864,-30720⟩⟩) .angle
d16b0235
d16b0236))
d16b0237)
d16b0238)))
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-49152,-36864⟩⟩) .realPart
d16b0239
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-43008,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,89088⟩,⟨-43008,-36864⟩⟩) .realPart
d16b0240
(covered_split (b := ⟨0,32,⟨86016,89088⟩,⟨-39936,-36864⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,87552⟩,⟨-39936,-36864⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨86016,87552⟩,⟨-39936,-36864⟩⟩) .angle
d16b0241
d16b0242)
d16b0243)
d16b0244))
d16b0245))
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .realPart
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-36864,-30720⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨86016,89088⟩,⟨-36864,-30720⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨86016,89088⟩,⟨-36864,-30720⟩⟩) .realPart
(covered_split (b := ⟨0,8,⟨86016,89088⟩,⟨-36864,-33792⟩⟩) .imagPart
d16b0246
d16b0247)
d16b0248)
d16b0249)
d16b0250)
(covered_split (b := ⟨0,16,⟨86016,92160⟩,⟨-30720,-24576⟩⟩) .imagPart
d16b0251
(covered_split (b := ⟨0,16,⟨89088,92160⟩,⟨-30720,-24576⟩⟩) .angle
d16b0252
d16b0253)))
(covered_split (b := ⟨16,32,⟨86016,92160⟩,⟨-36864,-24576⟩⟩) .imagPart
d16b0254
d16b0255)))
d16b0256))
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
(covered_split (b := ⟨32,48,⟨73728,79872⟩,⟨-49152,-36864⟩⟩) .realPart
d16b0257
d16b0258)
(covered_split (b := ⟨32,48,⟨79872,86016⟩,⟨-49152,-36864⟩⟩) .realPart
(covered_split (b := ⟨32,48,⟨79872,86016⟩,⟨-49152,-43008⟩⟩) .angle
d16b0259
d16b0260)
d16b0261))
(covered_split (b := ⟨48,64,⟨73728,86016⟩,⟨-49152,-36864⟩⟩) .imagPart
d16b0262
d16b0263))
d16b0264)
(covered_split (b := ⟨32,64,⟨86016,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨86016,92160⟩,⟨-49152,-24576⟩⟩) .angle
d16b0265
d16b0266)
d16b0267)))
(covered_split (b := ⟨0,64,⟨73728,98304⟩,⟨-24576,0⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨-24576,0⟩⟩) .imagPart
d16b0268
(covered_split (b := ⟨0,32,⟨86016,98304⟩,⟨-24576,0⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-24576,0⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨86016,92160⟩,⟨-24576,-12288⟩⟩) .angle
d16b0269
d16b0270)
d16b0271)
d16b0272))
d16b0273)))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d16b0274
(covered_split (b := ⟨64,128,⟨73728,98304⟩,⟨-49152,0⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-49152,0⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨-49152,-24576⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨73728,86016⟩,⟨-49152,-24576⟩⟩) .angle
d16b0275
d16b0276)
d16b0277)
d16b0278)
d16b0279)))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d16b0280
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d16b0281
(covered_split (b := ⟨0,32,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d16b0282
d16b0283))
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d16b0284
(covered_split (b := ⟨32,64,⟨0,49152⟩,⟨73728,98304⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨0,49152⟩,⟨73728,98304⟩⟩) .realPart
d16b0285
d16b0286)
(covered_split (b := ⟨48,64,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d16b0287
d16b0288)))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d16b0289
d16b0290)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
d16b0291
d16b0292)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .realPart
d16b0293
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d16b0294
(covered_split (b := ⟨64,96,⟨0,49152⟩,⟨73728,98304⟩⟩) .imagPart
d16b0295
(covered_split (b := ⟨64,96,⟨24576,49152⟩,⟨73728,98304⟩⟩) .angle
d16b0296
d16b0297)))
(covered_split (b := ⟨96,128,⟨0,49152⟩,⟨49152,98304⟩⟩) .realPart
d16b0298
d16b0299))
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨49152,73728⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,73728⟩,⟨49152,98304⟩⟩) .realPart
d16b0300
d16b0301)
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨49152,73728⟩,⟨49152,73728⟩⟩) .angle
d16b0302
d16b0303)
d16b0304))
d16b0305))))))

end EHP.Certificates.QuinticDisk

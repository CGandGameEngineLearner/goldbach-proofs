module

public import EHP.Certificates.Generated.QuinticDisk.Row05.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row05.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row05.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row05.Group03
public import EHP.Certificates.Generated.QuinticDisk.Row05.Group04
public import EHP.Certificates.Generated.QuinticDisk.Row05.Group05

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row05 : Covered 5 380 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d05b0000
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .realPart
d05b0001
d05b0002))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d05b0003
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .realPart
d05b0004
d05b0005)))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d05b0006
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d05b0007
d05b0008)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
d05b0009
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d05b0010
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .realPart
d05b0011
d05b0012)
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-24576,-12288⟩,⟨-98304,-73728⟩⟩) .realPart
d05b0013
d05b0014)
d05b0015)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d05b0016
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .angle
d05b0017
d05b0018)))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d05b0019
d05b0020))))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,4,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d05b0021
d05b0022)
(covered_split (b := ⟨0,4,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,2,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
d05b0023
d05b0024)
d05b0025))
d05b0026)
(covered_split (b := ⟨4,8,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
d05b0027
d05b0028))
(covered_split (b := ⟨8,16,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
d05b0029
d05b0030))
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d05b0031
(covered_split (b := ⟨16,32,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d05b0032
d05b0033))
(covered_split (b := ⟨16,32,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
d05b0034
d05b0035)))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d05b0036
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d05b0037
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨32,48,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d05b0038
d05b0039)
d05b0040)))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .realPart
d05b0041
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
d05b0042
d05b0043))
d05b0044)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .imagPart
d05b0045
(covered_split (b := ⟨64,128,⟨-73728,-49152⟩,⟨0,98304⟩⟩) .realPart
d05b0046
d05b0047))
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨0,98304⟩⟩) .realPart
d05b0048
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .angle
d05b0049
d05b0050)
(covered_split (b := ⟨64,96,⟨-36864,-24576⟩,⟨49152,98304⟩⟩) .angle
d05b0051
d05b0052)))
(covered_split (b := ⟨64,96,⟨-24576,0⟩,⟨0,98304⟩⟩) .realPart
d05b0053
d05b0054))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d05b0055
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d05b0056
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .imagPart
d05b0057
(covered_split (b := ⟨96,128,⟨-36864,-24576⟩,⟨73728,98304⟩⟩) .angle
d05b0058
d05b0059)))
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .realPart
d05b0060
d05b0061)))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d05b0062
d05b0063)
d05b0064)
d05b0065)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
d05b0066
d05b0067)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d05b0068
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .realPart
d05b0069
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .angle
d05b0070
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨-24576,0⟩⟩) .imagPart
d05b0071
d05b0072))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,49152⟩⟩) .imagPart
d05b0073
(covered_split (b := ⟨0,64,⟨24576,49152⟩,⟨0,49152⟩⟩) .realPart
d05b0074
d05b0075))
d05b0076)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d05b0077
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,49152⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,36864⟩⟩) .imagPart
d05b0078
(covered_split (b := ⟨0,32,⟨73728,98304⟩,⟨24576,36864⟩⟩) .angle
d05b0079
d05b0080))
d05b0081))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨49152,73728⟩,⟨0,49152⟩⟩) .realPart
d05b0082
d05b0083)
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
d05b0084
(covered_split (b := ⟨32,64,⟨73728,98304⟩,⟨24576,49152⟩⟩) .angle
d05b0085
d05b0086))))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d05b0087
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨49152,98304⟩⟩) .realPart
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨49152,73728⟩⟩) .imagPart
d05b0088
d05b0089)
d05b0090))
d05b0091)
d05b0092)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d05b0093
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d05b0094
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,24576⟩⟩) .realPart
d05b0095
d05b0096)
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨24576,49152⟩⟩) .imagPart
d05b0097
d05b0098)))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d05b0099
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨96,128,⟨73728,98304⟩,⟨0,24576⟩⟩) .angle
d05b0100
d05b0101)
d05b0102)))
d05b0103)))))

end EHP.Certificates.QuinticDisk

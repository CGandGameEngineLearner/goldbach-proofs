module

public import EHP.Certificates.Generated.QuinticDisk.Row06.Group00
public import EHP.Certificates.Generated.QuinticDisk.Row06.Group01
public import EHP.Certificates.Generated.QuinticDisk.Row06.Group02
public import EHP.Certificates.Generated.QuinticDisk.Row06.Group03

@[expose] public section
namespace EHP.Certificates.QuinticDisk

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem row06 : Covered 6 412 root :=
  (covered_split (b := ⟨0,128,⟨-98304,98304⟩,⟨-98304,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d06b0000
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-98304,-73728⟩⟩) .realPart
d06b0001
d06b0002))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d06b0003
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-73728,-49152⟩⟩) .imagPart
d06b0004
d06b0005)))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨-49152,0⟩⟩) .imagPart
d06b0006
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨-49152,0⟩⟩) .imagPart
d06b0007
d06b0008)))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨-98304,0⟩⟩) .imagPart
d06b0009
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨-98304,-49152⟩⟩) .imagPart
d06b0010
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-49152⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .angle
d06b0011
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨-98304,-73728⟩⟩) .imagPart
d06b0012
d06b0013))
(covered_split (b := ⟨64,128,⟨-24576,0⟩,⟨-73728,-49152⟩⟩) .angle
d06b0014
d06b0015)))
d06b0016)))
(covered_split (b := ⟨0,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨0,49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨0,49152⟩⟩) .realPart
d06b0017
(covered_split (b := ⟨0,32,⟨-98304,-49152⟩,⟨24576,49152⟩⟩) .imagPart
d06b0018
d06b0019))
d06b0020)
(covered_split (b := ⟨0,64,⟨-49152,0⟩,⟨0,49152⟩⟩) .realPart
d06b0021
d06b0022))
(covered_split (b := ⟨0,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,16,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,16,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,8,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .angle
d06b0023
d06b0024)
d06b0025)
d06b0026)
(covered_split (b := ⟨16,32,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
d06b0027
d06b0028))
(covered_split (b := ⟨32,64,⟨-98304,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-98304,-49152⟩,⟨49152,98304⟩⟩) .imagPart
d06b0029
(covered_split (b := ⟨32,64,⟨-73728,-49152⟩,⟨49152,98304⟩⟩) .angle
d06b0030
d06b0031))
(covered_split (b := ⟨32,64,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨32,64,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .angle
d06b0032
d06b0033)
d06b0034))))
(covered_split (b := ⟨64,128,⟨-98304,0⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨-98304,-49152⟩,⟨0,98304⟩⟩) .realPart
d06b0035
d06b0036)
(covered_split (b := ⟨64,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d06b0037
(covered_split (b := ⟨64,96,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨64,96,⟨-49152,-36864⟩,⟨49152,98304⟩⟩) .realPart
d06b0038
d06b0039)
d06b0040)
d06b0041))
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨0,98304⟩⟩) .realPart
d06b0042
(covered_split (b := ⟨96,128,⟨-49152,0⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨49152,98304⟩⟩) .realPart
d06b0043
(covered_split (b := ⟨96,128,⟨-49152,-24576⟩,⟨73728,98304⟩⟩) .angle
d06b0044
d06b0045))
(covered_split (b := ⟨96,128,⟨-24576,0⟩,⟨49152,98304⟩⟩) .realPart
d06b0046
d06b0047)))))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,98304⟩⟩) .realPart
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,0⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨-98304,-49152⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨-98304,-49152⟩⟩) .realPart
d06b0048
d06b0049)
d06b0050)
d06b0051)
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨-98304,0⟩⟩) .imagPart
(covered_split (b := ⟨64,128,⟨0,49152⟩,⟨-98304,0⟩⟩) .realPart
d06b0052
d06b0053)
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-98304,0⟩⟩) .realPart
d06b0054
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨-49152,0⟩⟩) .imagPart
d06b0055
d06b0056))))
(covered_split (b := ⟨0,128,⟨0,98304⟩,⟨0,98304⟩⟩) .angle
(covered_split (b := ⟨0,64,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,64,⟨0,49152⟩,⟨0,98304⟩⟩) .realPart
d06b0057
d06b0058)
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
d06b0059
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨24576,49152⟩⟩) .realPart
d06b0060
d06b0061))
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,49152⟩⟩) .realPart
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨0,24576⟩⟩) .imagPart
d06b0062
d06b0063)
(covered_split (b := ⟨32,64,⟨49152,98304⟩,⟨24576,49152⟩⟩) .imagPart
d06b0064
d06b0065)))
(covered_split (b := ⟨0,64,⟨49152,98304⟩,⟨49152,98304⟩⟩) .angle
(covered_split (b := ⟨0,32,⟨49152,98304⟩,⟨49152,98304⟩⟩) .imagPart
(covered_split (b := ⟨0,32,⟨49152,73728⟩,⟨49152,98304⟩⟩) .imagPart
d06b0066
(covered_split (b := ⟨0,32,⟨61440,73728⟩,⟨49152,98304⟩⟩) .realPart
d06b0067
d06b0068))
d06b0069)
d06b0070)))
(covered_split (b := ⟨64,128,⟨0,98304⟩,⟨0,98304⟩⟩) .imagPart
d06b0071
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,98304⟩⟩) .realPart
(covered_split (b := ⟨64,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .angle
(covered_split (b := ⟨64,96,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d06b0072
(covered_split (b := ⟨64,96,⟨73728,98304⟩,⟨0,49152⟩⟩) .realPart
d06b0073
d06b0074))
(covered_split (b := ⟨96,128,⟨49152,98304⟩,⟨0,49152⟩⟩) .imagPart
d06b0075
d06b0076))
d06b0077)))))

end EHP.Certificates.QuinticDisk

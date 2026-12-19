module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf000W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf007W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf014W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf021W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf028W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf035W008
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf043W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf050W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf057W003
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf060W004
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf064W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf071W007
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Leaf078W008

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem ph0_0 : Covered grid 30457 0 14 :=
  .join 0 7 7 leaf000_007 leaf007_007

private theorem ph0_1 : Covered grid 30457 14 14 :=
  .join 14 7 7 leaf014_007 leaf021_007

private theorem ph0_2 : Covered grid 30457 28 15 :=
  .join 28 7 8 leaf028_007 leaf035_008

private theorem ph0_3 : Covered grid 30457 43 14 :=
  .join 43 7 7 leaf043_007 leaf050_007

private theorem ph0_4 : Covered grid 30457 57 7 :=
  .join 57 3 4 leaf057_003 leaf060_004

private theorem ph0_5 : Covered grid 30457 64 14 :=
  .join 64 7 7 leaf064_007 leaf071_007

private theorem ph1_0 : Covered grid 30457 0 28 :=
  .join 0 14 14 ph0_0 ph0_1

private theorem ph1_1 : Covered grid 30457 28 29 :=
  .join 28 15 14 ph0_2 ph0_3

private theorem ph1_2 : Covered grid 30457 57 21 :=
  .join 57 7 14 ph0_4 ph0_5

private theorem ph2_0 : Covered grid 30457 0 57 :=
  .join 0 28 29 ph1_0 ph1_1

private theorem ph2_1 : Covered grid 30457 57 29 :=
  .join 57 21 8 ph1_2 leaf078_008

private theorem ph3_0 : Covered grid 30457 0 86 :=
  .join 0 57 29 ph2_0 ph2_1

theorem cover : Covered grid 30457 0 86 := ph3_0

end EHP.Certificates.SexticBands.ThreeQuarters

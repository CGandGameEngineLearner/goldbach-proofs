module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A078W008R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf078W008Join_0_0 : Block grid 78 8 0 64 7426 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3754) (v:=3672) blockA078W008R000 blockA078W008R032

private theorem Leaf078W008Join_0_1 : Block grid 78 8 64 128 7206 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=3389) (v:=3817) blockA078W008R064 blockA078W008R096

private theorem Leaf078W008Join_0_2 : Block grid 78 8 128 192 4036 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3531) (v:=505) blockA078W008R128 blockA078W008R160

private theorem Leaf078W008Join_0_3 : Block grid 78 8 192 256 1265 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=105) (v:=1160) blockA078W008R192 blockA078W008R224

private theorem Leaf078W008Join_0_4 : Block grid 78 8 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA078W008R256 blockA078W008R288

private theorem Leaf078W008Join_0_5 : Block grid 78 8 320 384 1519 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=323) (v:=1196) blockA078W008R320 blockA078W008R352

private theorem Leaf078W008Join_0_6 : Block grid 78 8 384 448 1491 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=0) (v:=1491) blockA078W008R384 blockA078W008R416

private theorem Leaf078W008Join_0_7 : Block grid 78 8 448 512 7514 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=3922) (v:=3592) blockA078W008R448 blockA078W008R480

private theorem Leaf078W008Join_1_0 : Block grid 78 8 0 128 14632 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7426) (v:=7206) Leaf078W008Join_0_0 Leaf078W008Join_0_1

private theorem Leaf078W008Join_1_1 : Block grid 78 8 128 256 5301 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=4036) (v:=1265) Leaf078W008Join_0_2 Leaf078W008Join_0_3

private theorem Leaf078W008Join_1_2 : Block grid 78 8 256 384 1519 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=1519) Leaf078W008Join_0_4 Leaf078W008Join_0_5

private theorem Leaf078W008Join_1_3 : Block grid 78 8 384 512 9005 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1491) (v:=7514) Leaf078W008Join_0_6 Leaf078W008Join_0_7

private theorem Leaf078W008Join_2_0 : Block grid 78 8 0 256 19933 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14632) (v:=5301) Leaf078W008Join_1_0 Leaf078W008Join_1_1

private theorem Leaf078W008Join_2_1 : Block grid 78 8 256 512 10524 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=1519) (v:=9005) Leaf078W008Join_1_2 Leaf078W008Join_1_3

private theorem Leaf078W008Join_3_0 : Block grid 78 8 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=19933) (v:=10524) Leaf078W008Join_2_0 Leaf078W008Join_2_1

theorem leaf078_008 : Covered grid 30457 78 8 :=
  .leaf 78 8 30457 (by decide) (by decide) Leaf078W008Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

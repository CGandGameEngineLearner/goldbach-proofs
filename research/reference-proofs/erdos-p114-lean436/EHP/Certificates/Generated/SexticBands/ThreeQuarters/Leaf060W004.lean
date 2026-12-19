module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A060W004R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf060W004Join_0_0 : Block grid 60 4 0 64 7610 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3991) (v:=3619) blockA060W004R000 blockA060W004R032

private theorem Leaf060W004Join_0_1 : Block grid 60 4 64 128 6525 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2946) (v:=3579) blockA060W004R064 blockA060W004R096

private theorem Leaf060W004Join_0_2 : Block grid 60 4 128 192 3901 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3407) (v:=494) blockA060W004R128 blockA060W004R160

private theorem Leaf060W004Join_0_3 : Block grid 60 4 192 256 705 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=705) blockA060W004R192 blockA060W004R224

private theorem Leaf060W004Join_0_4 : Block grid 60 4 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA060W004R256 blockA060W004R288

private theorem Leaf060W004Join_0_5 : Block grid 60 4 320 384 2207 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=364) (v:=1843) blockA060W004R320 blockA060W004R352

private theorem Leaf060W004Join_0_6 : Block grid 60 4 384 448 1715 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=242) (v:=1473) blockA060W004R384 blockA060W004R416

private theorem Leaf060W004Join_0_7 : Block grid 60 4 448 512 7794 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4001) (v:=3793) blockA060W004R448 blockA060W004R480

private theorem Leaf060W004Join_1_0 : Block grid 60 4 0 128 14135 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7610) (v:=6525) Leaf060W004Join_0_0 Leaf060W004Join_0_1

private theorem Leaf060W004Join_1_1 : Block grid 60 4 128 256 4606 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3901) (v:=705) Leaf060W004Join_0_2 Leaf060W004Join_0_3

private theorem Leaf060W004Join_1_2 : Block grid 60 4 256 384 2207 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2207) Leaf060W004Join_0_4 Leaf060W004Join_0_5

private theorem Leaf060W004Join_1_3 : Block grid 60 4 384 512 9509 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1715) (v:=7794) Leaf060W004Join_0_6 Leaf060W004Join_0_7

private theorem Leaf060W004Join_2_0 : Block grid 60 4 0 256 18741 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14135) (v:=4606) Leaf060W004Join_1_0 Leaf060W004Join_1_1

private theorem Leaf060W004Join_2_1 : Block grid 60 4 256 512 11716 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2207) (v:=9509) Leaf060W004Join_1_2 Leaf060W004Join_1_3

private theorem Leaf060W004Join_3_0 : Block grid 60 4 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=18741) (v:=11716) Leaf060W004Join_2_0 Leaf060W004Join_2_1

theorem leaf060_004 : Covered grid 30457 60 4 :=
  .leaf 60 4 30457 (by decide) (by decide) Leaf060W004Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

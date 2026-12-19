module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A035W008R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf035W008Join_0_0 : Block grid 35 8 0 64 7987 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4143) (v:=3844) blockA035W008R000 blockA035W008R032

private theorem Leaf035W008Join_0_1 : Block grid 35 8 64 128 5412 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2192) (v:=3220) blockA035W008R064 blockA035W008R096

private theorem Leaf035W008Join_0_2 : Block grid 35 8 128 192 3743 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3254) (v:=489) blockA035W008R128 blockA035W008R160

private theorem Leaf035W008Join_0_3 : Block grid 35 8 192 256 201 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=201) blockA035W008R192 blockA035W008R224

private theorem Leaf035W008Join_0_4 : Block grid 35 8 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA035W008R256 blockA035W008R288

private theorem Leaf035W008Join_0_5 : Block grid 35 8 320 384 2702 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=407) (v:=2295) blockA035W008R320 blockA035W008R352

private theorem Leaf035W008Join_0_6 : Block grid 35 8 384 448 2340 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=864) (v:=1476) blockA035W008R384 blockA035W008R416

private theorem Leaf035W008Join_0_7 : Block grid 35 8 448 512 8072 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4088) (v:=3984) blockA035W008R448 blockA035W008R480

private theorem Leaf035W008Join_1_0 : Block grid 35 8 0 128 13399 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7987) (v:=5412) Leaf035W008Join_0_0 Leaf035W008Join_0_1

private theorem Leaf035W008Join_1_1 : Block grid 35 8 128 256 3944 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3743) (v:=201) Leaf035W008Join_0_2 Leaf035W008Join_0_3

private theorem Leaf035W008Join_1_2 : Block grid 35 8 256 384 2702 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2702) Leaf035W008Join_0_4 Leaf035W008Join_0_5

private theorem Leaf035W008Join_1_3 : Block grid 35 8 384 512 10412 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=2340) (v:=8072) Leaf035W008Join_0_6 Leaf035W008Join_0_7

private theorem Leaf035W008Join_2_0 : Block grid 35 8 0 256 17343 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13399) (v:=3944) Leaf035W008Join_1_0 Leaf035W008Join_1_1

private theorem Leaf035W008Join_2_1 : Block grid 35 8 256 512 13114 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2702) (v:=10412) Leaf035W008Join_1_2 Leaf035W008Join_1_3

private theorem Leaf035W008Join_3_0 : Block grid 35 8 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=17343) (v:=13114) Leaf035W008Join_2_0 Leaf035W008Join_2_1

theorem leaf035_008 : Covered grid 30457 35 8 :=
  .leaf 35 8 30457 (by decide) (by decide) Leaf035W008Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

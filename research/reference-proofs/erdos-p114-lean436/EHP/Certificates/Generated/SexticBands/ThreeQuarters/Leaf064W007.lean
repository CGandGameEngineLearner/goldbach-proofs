module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A064W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf064W007Join_0_0 : Block grid 64 7 0 64 7595 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3957) (v:=3638) blockA064W007R000 blockA064W007R032

private theorem Leaf064W007Join_0_1 : Block grid 64 7 64 128 6667 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=3028) (v:=3639) blockA064W007R064 blockA064W007R096

private theorem Leaf064W007Join_0_2 : Block grid 64 7 128 192 3969 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3466) (v:=503) blockA064W007R128 blockA064W007R160

private theorem Leaf064W007Join_0_3 : Block grid 64 7 192 256 820 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=820) blockA064W007R192 blockA064W007R224

private theorem Leaf064W007Join_0_4 : Block grid 64 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA064W007R256 blockA064W007R288

private theorem Leaf064W007Join_0_5 : Block grid 64 7 320 384 2038 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=360) (v:=1678) blockA064W007R320 blockA064W007R352

private theorem Leaf064W007Join_0_6 : Block grid 64 7 384 448 1608 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=119) (v:=1489) blockA064W007R384 blockA064W007R416

private theorem Leaf064W007Join_0_7 : Block grid 64 7 448 512 7760 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4000) (v:=3760) blockA064W007R448 blockA064W007R480

private theorem Leaf064W007Join_1_0 : Block grid 64 7 0 128 14262 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7595) (v:=6667) Leaf064W007Join_0_0 Leaf064W007Join_0_1

private theorem Leaf064W007Join_1_1 : Block grid 64 7 128 256 4789 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3969) (v:=820) Leaf064W007Join_0_2 Leaf064W007Join_0_3

private theorem Leaf064W007Join_1_2 : Block grid 64 7 256 384 2038 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2038) Leaf064W007Join_0_4 Leaf064W007Join_0_5

private theorem Leaf064W007Join_1_3 : Block grid 64 7 384 512 9368 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1608) (v:=7760) Leaf064W007Join_0_6 Leaf064W007Join_0_7

private theorem Leaf064W007Join_2_0 : Block grid 64 7 0 256 19051 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14262) (v:=4789) Leaf064W007Join_1_0 Leaf064W007Join_1_1

private theorem Leaf064W007Join_2_1 : Block grid 64 7 256 512 11406 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2038) (v:=9368) Leaf064W007Join_1_2 Leaf064W007Join_1_3

private theorem Leaf064W007Join_3_0 : Block grid 64 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=19051) (v:=11406) Leaf064W007Join_2_0 Leaf064W007Join_2_1

theorem leaf064_007 : Covered grid 30457 64 7 :=
  .leaf 64 7 30457 (by decide) (by decide) Leaf064W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

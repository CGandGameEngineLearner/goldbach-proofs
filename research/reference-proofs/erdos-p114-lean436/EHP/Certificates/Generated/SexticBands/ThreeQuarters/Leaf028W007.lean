module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A028W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf028W007Join_0_0 : Block grid 28 7 0 64 8031 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4147) (v:=3884) blockA028W007R000 blockA028W007R032

private theorem Leaf028W007Join_0_1 : Block grid 28 7 64 128 5128 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2048) (v:=3080) blockA028W007R064 blockA028W007R096

private theorem Leaf028W007Join_0_2 : Block grid 28 7 128 192 3654 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3171) (v:=483) blockA028W007R128 blockA028W007R160

private theorem Leaf028W007Join_0_3 : Block grid 28 7 192 256 120 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=120) blockA028W007R192 blockA028W007R224

private theorem Leaf028W007Join_0_4 : Block grid 28 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA028W007R256 blockA028W007R288

private theorem Leaf028W007Join_0_5 : Block grid 28 7 320 384 2828 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=417) (v:=2411) blockA028W007R320 blockA028W007R352

private theorem Leaf028W007Join_0_6 : Block grid 28 7 384 448 2605 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1148) (v:=1457) blockA028W007R384 blockA028W007R416

private theorem Leaf028W007Join_0_7 : Block grid 28 7 448 512 8091 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4079) (v:=4012) blockA028W007R448 blockA028W007R480

private theorem Leaf028W007Join_1_0 : Block grid 28 7 0 128 13159 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8031) (v:=5128) Leaf028W007Join_0_0 Leaf028W007Join_0_1

private theorem Leaf028W007Join_1_1 : Block grid 28 7 128 256 3774 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3654) (v:=120) Leaf028W007Join_0_2 Leaf028W007Join_0_3

private theorem Leaf028W007Join_1_2 : Block grid 28 7 256 384 2828 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2828) Leaf028W007Join_0_4 Leaf028W007Join_0_5

private theorem Leaf028W007Join_1_3 : Block grid 28 7 384 512 10696 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=2605) (v:=8091) Leaf028W007Join_0_6 Leaf028W007Join_0_7

private theorem Leaf028W007Join_2_0 : Block grid 28 7 0 256 16933 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13159) (v:=3774) Leaf028W007Join_1_0 Leaf028W007Join_1_1

private theorem Leaf028W007Join_2_1 : Block grid 28 7 256 512 13524 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2828) (v:=10696) Leaf028W007Join_1_2 Leaf028W007Join_1_3

private theorem Leaf028W007Join_3_0 : Block grid 28 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=16933) (v:=13524) Leaf028W007Join_2_0 Leaf028W007Join_2_1

theorem leaf028_007 : Covered grid 30457 28 7 :=
  .leaf 28 7 30457 (by decide) (by decide) Leaf028W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

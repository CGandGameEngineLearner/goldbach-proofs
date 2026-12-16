module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A071W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf071W007Join_0_0 : Block grid 71 7 0 64 7504 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=3855) (v:=3649) blockA071W007R000 blockA071W007R032

private theorem Leaf071W007Join_0_1 : Block grid 71 7 64 128 6974 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=3248) (v:=3726) blockA071W007R064 blockA071W007R096

private theorem Leaf071W007Join_0_2 : Block grid 71 7 128 192 3991 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3488) (v:=503) blockA071W007R128 blockA071W007R160

private theorem Leaf071W007Join_0_3 : Block grid 71 7 192 256 1030 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=29) (v:=1001) blockA071W007R192 blockA071W007R224

private theorem Leaf071W007Join_0_4 : Block grid 71 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA071W007R256 blockA071W007R288

private theorem Leaf071W007Join_0_5 : Block grid 71 7 320 384 1814 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=342) (v:=1472) blockA071W007R320 blockA071W007R352

private theorem Leaf071W007Join_0_6 : Block grid 71 7 384 448 1521 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=34) (v:=1487) blockA071W007R384 blockA071W007R416

private theorem Leaf071W007Join_0_7 : Block grid 71 7 448 512 7623 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=3953) (v:=3670) blockA071W007R448 blockA071W007R480

private theorem Leaf071W007Join_1_0 : Block grid 71 7 0 128 14478 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7504) (v:=6974) Leaf071W007Join_0_0 Leaf071W007Join_0_1

private theorem Leaf071W007Join_1_1 : Block grid 71 7 128 256 5021 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3991) (v:=1030) Leaf071W007Join_0_2 Leaf071W007Join_0_3

private theorem Leaf071W007Join_1_2 : Block grid 71 7 256 384 1814 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=1814) Leaf071W007Join_0_4 Leaf071W007Join_0_5

private theorem Leaf071W007Join_1_3 : Block grid 71 7 384 512 9144 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1521) (v:=7623) Leaf071W007Join_0_6 Leaf071W007Join_0_7

private theorem Leaf071W007Join_2_0 : Block grid 71 7 0 256 19499 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14478) (v:=5021) Leaf071W007Join_1_0 Leaf071W007Join_1_1

private theorem Leaf071W007Join_2_1 : Block grid 71 7 256 512 10958 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=1814) (v:=9144) Leaf071W007Join_1_2 Leaf071W007Join_1_3

private theorem Leaf071W007Join_3_0 : Block grid 71 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=19499) (v:=10958) Leaf071W007Join_2_0 Leaf071W007Join_2_1

theorem leaf071_007 : Covered grid 30457 71 7 :=
  .leaf 71 7 30457 (by decide) (by decide) Leaf071W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

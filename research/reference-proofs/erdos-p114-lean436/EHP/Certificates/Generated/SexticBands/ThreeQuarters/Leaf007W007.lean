module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A007W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf007W007Join_0_0 : Block grid 7 7 0 64 8130 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4145) (v:=3985) blockA007W007R000 blockA007W007R032

private theorem Leaf007W007Join_0_1 : Block grid 7 7 64 128 4240 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1631) (v:=2609) blockA007W007R064 blockA007W007R096

private theorem Leaf007W007Join_0_2 : Block grid 7 7 128 192 3422 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=2959) (v:=463) blockA007W007R128 blockA007W007R160

private theorem Leaf007W007Join_0_3 : Block grid 7 7 192 256 0 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=0) blockA007W007R192 blockA007W007R224

private theorem Leaf007W007Join_0_4 : Block grid 7 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA007W007R256 blockA007W007R288

private theorem Leaf007W007Join_0_5 : Block grid 7 7 320 384 3149 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=440) (v:=2709) blockA007W007R320 blockA007W007R352

private theorem Leaf007W007Join_0_6 : Block grid 7 7 384 448 3388 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1965) (v:=1423) blockA007W007R384 blockA007W007R416

private theorem Leaf007W007Join_0_7 : Block grid 7 7 448 512 8128 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4038) (v:=4090) blockA007W007R448 blockA007W007R480

private theorem Leaf007W007Join_1_0 : Block grid 7 7 0 128 12370 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8130) (v:=4240) Leaf007W007Join_0_0 Leaf007W007Join_0_1

private theorem Leaf007W007Join_1_1 : Block grid 7 7 128 256 3422 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3422) (v:=0) Leaf007W007Join_0_2 Leaf007W007Join_0_3

private theorem Leaf007W007Join_1_2 : Block grid 7 7 256 384 3149 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=3149) Leaf007W007Join_0_4 Leaf007W007Join_0_5

private theorem Leaf007W007Join_1_3 : Block grid 7 7 384 512 11516 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=3388) (v:=8128) Leaf007W007Join_0_6 Leaf007W007Join_0_7

private theorem Leaf007W007Join_2_0 : Block grid 7 7 0 256 15792 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=12370) (v:=3422) Leaf007W007Join_1_0 Leaf007W007Join_1_1

private theorem Leaf007W007Join_2_1 : Block grid 7 7 256 512 14665 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=3149) (v:=11516) Leaf007W007Join_1_2 Leaf007W007Join_1_3

private theorem Leaf007W007Join_3_0 : Block grid 7 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=15792) (v:=14665) Leaf007W007Join_2_0 Leaf007W007Join_2_1

theorem leaf007_007 : Covered grid 30457 7 7 :=
  .leaf 7 7 30457 (by decide) (by decide) Leaf007W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

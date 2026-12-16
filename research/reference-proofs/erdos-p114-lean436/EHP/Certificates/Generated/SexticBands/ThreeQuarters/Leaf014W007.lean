module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A014W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf014W007Join_0_0 : Block grid 14 7 0 64 8105 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4154) (v:=3951) blockA014W007R000 blockA014W007R032

private theorem Leaf014W007Join_0_1 : Block grid 14 7 64 128 4525 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1755) (v:=2770) blockA014W007R064 blockA014W007R096

private theorem Leaf014W007Join_0_2 : Block grid 14 7 128 192 3510 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3043) (v:=467) blockA014W007R128 blockA014W007R160

private theorem Leaf014W007Join_0_3 : Block grid 14 7 192 256 20 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=20) blockA014W007R192 blockA014W007R224

private theorem Leaf014W007Join_0_4 : Block grid 14 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA014W007R256 blockA014W007R288

private theorem Leaf014W007Join_0_5 : Block grid 14 7 320 384 3044 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=433) (v:=2611) blockA014W007R320 blockA014W007R352

private theorem Leaf014W007Join_0_6 : Block grid 14 7 384 448 3119 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1690) (v:=1429) blockA014W007R384 blockA014W007R416

private theorem Leaf014W007Join_0_7 : Block grid 14 7 448 512 8134 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4059) (v:=4075) blockA014W007R448 blockA014W007R480

private theorem Leaf014W007Join_1_0 : Block grid 14 7 0 128 12630 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8105) (v:=4525) Leaf014W007Join_0_0 Leaf014W007Join_0_1

private theorem Leaf014W007Join_1_1 : Block grid 14 7 128 256 3530 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3510) (v:=20) Leaf014W007Join_0_2 Leaf014W007Join_0_3

private theorem Leaf014W007Join_1_2 : Block grid 14 7 256 384 3044 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=3044) Leaf014W007Join_0_4 Leaf014W007Join_0_5

private theorem Leaf014W007Join_1_3 : Block grid 14 7 384 512 11253 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=3119) (v:=8134) Leaf014W007Join_0_6 Leaf014W007Join_0_7

private theorem Leaf014W007Join_2_0 : Block grid 14 7 0 256 16160 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=12630) (v:=3530) Leaf014W007Join_1_0 Leaf014W007Join_1_1

private theorem Leaf014W007Join_2_1 : Block grid 14 7 256 512 14297 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=3044) (v:=11253) Leaf014W007Join_1_2 Leaf014W007Join_1_3

private theorem Leaf014W007Join_3_0 : Block grid 14 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=16160) (v:=14297) Leaf014W007Join_2_0 Leaf014W007Join_2_1

theorem leaf014_007 : Covered grid 30457 14 7 :=
  .leaf 14 7 30457 (by decide) (by decide) Leaf014W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

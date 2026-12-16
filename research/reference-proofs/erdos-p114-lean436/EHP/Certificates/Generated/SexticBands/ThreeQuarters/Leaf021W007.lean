module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A021W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf021W007Join_0_0 : Block grid 21 7 0 64 8063 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4142) (v:=3921) blockA021W007R000 blockA021W007R032

private theorem Leaf021W007Join_0_1 : Block grid 21 7 64 128 4829 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1887) (v:=2942) blockA021W007R064 blockA021W007R096

private theorem Leaf021W007Join_0_2 : Block grid 21 7 128 192 3589 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3114) (v:=475) blockA021W007R128 blockA021W007R160

private theorem Leaf021W007Join_0_3 : Block grid 21 7 192 256 58 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=58) blockA021W007R192 blockA021W007R224

private theorem Leaf021W007Join_0_4 : Block grid 21 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA021W007R256 blockA021W007R288

private theorem Leaf021W007Join_0_5 : Block grid 21 7 320 384 2951 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=424) (v:=2527) blockA021W007R320 blockA021W007R352

private theorem Leaf021W007Join_0_6 : Block grid 21 7 384 448 2846 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=1404) (v:=1442) blockA021W007R384 blockA021W007R416

private theorem Leaf021W007Join_0_7 : Block grid 21 7 448 512 8121 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4075) (v:=4046) blockA021W007R448 blockA021W007R480

private theorem Leaf021W007Join_1_0 : Block grid 21 7 0 128 12892 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=8063) (v:=4829) Leaf021W007Join_0_0 Leaf021W007Join_0_1

private theorem Leaf021W007Join_1_1 : Block grid 21 7 128 256 3647 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3589) (v:=58) Leaf021W007Join_0_2 Leaf021W007Join_0_3

private theorem Leaf021W007Join_1_2 : Block grid 21 7 256 384 2951 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2951) Leaf021W007Join_0_4 Leaf021W007Join_0_5

private theorem Leaf021W007Join_1_3 : Block grid 21 7 384 512 10967 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=2846) (v:=8121) Leaf021W007Join_0_6 Leaf021W007Join_0_7

private theorem Leaf021W007Join_2_0 : Block grid 21 7 0 256 16539 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=12892) (v:=3647) Leaf021W007Join_1_0 Leaf021W007Join_1_1

private theorem Leaf021W007Join_2_1 : Block grid 21 7 256 512 13918 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2951) (v:=10967) Leaf021W007Join_1_2 Leaf021W007Join_1_3

private theorem Leaf021W007Join_3_0 : Block grid 21 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=16539) (v:=13918) Leaf021W007Join_2_0 Leaf021W007Join_2_1

theorem leaf021_007 : Covered grid 30457 21 7 :=
  .leaf 21 7 30457 (by decide) (by decide) Leaf021W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.Pilot
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R020
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A000W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf000W007Join_0_0 : Block grid 0 7 0 20 2512 :=
  SexticBands.join (i:=0) (j:=16) (k:=20) (u:=1981) (v:=531) blockA000W007R000 blockA000W007R016

private theorem Leaf000W007Join_0_1 : Block grid 0 7 20 64 5628 :=
  SexticBands.join (i:=20) (j:=32) (k:=64) (u:=1616) (v:=4012) blockA000W007R020 blockA000W007R032

private theorem Leaf000W007Join_0_2 : Block grid 0 7 64 128 3947 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=1523) (v:=2424) blockA000W007R064 blockA000W007R096

private theorem Leaf000W007Join_0_3 : Block grid 0 7 128 192 3332 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=2877) (v:=455) blockA000W007R128 blockA000W007R160

private theorem Leaf000W007Join_0_4 : Block grid 0 7 192 256 0 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=0) blockA000W007R192 blockA000W007R224

private theorem Leaf000W007Join_0_5 : Block grid 0 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA000W007R256 blockA000W007R288

private theorem Leaf000W007Join_0_6 : Block grid 0 7 320 384 3251 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=448) (v:=2803) blockA000W007R320 blockA000W007R352

private theorem Leaf000W007Join_0_7 : Block grid 0 7 384 448 3658 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=2199) (v:=1459) blockA000W007R384 blockA000W007R416

private theorem Leaf000W007Join_0_8 : Block grid 0 7 448 512 8129 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4022) (v:=4107) blockA000W007R448 blockA000W007R480

private theorem Leaf000W007Join_1_0 : Block grid 0 7 0 64 8140 :=
  SexticBands.join (i:=0) (j:=20) (k:=64) (u:=2512) (v:=5628) Leaf000W007Join_0_0 Leaf000W007Join_0_1

private theorem Leaf000W007Join_1_1 : Block grid 0 7 64 192 7279 :=
  SexticBands.join (i:=64) (j:=128) (k:=192) (u:=3947) (v:=3332) Leaf000W007Join_0_2 Leaf000W007Join_0_3

private theorem Leaf000W007Join_1_2 : Block grid 0 7 192 320 0 :=
  SexticBands.join (i:=192) (j:=256) (k:=320) (u:=0) (v:=0) Leaf000W007Join_0_4 Leaf000W007Join_0_5

private theorem Leaf000W007Join_1_3 : Block grid 0 7 320 448 6909 :=
  SexticBands.join (i:=320) (j:=384) (k:=448) (u:=3251) (v:=3658) Leaf000W007Join_0_6 Leaf000W007Join_0_7

private theorem Leaf000W007Join_2_0 : Block grid 0 7 0 192 15419 :=
  SexticBands.join (i:=0) (j:=64) (k:=192) (u:=8140) (v:=7279) Leaf000W007Join_1_0 Leaf000W007Join_1_1

private theorem Leaf000W007Join_2_1 : Block grid 0 7 192 448 6909 :=
  SexticBands.join (i:=192) (j:=320) (k:=448) (u:=0) (v:=6909) Leaf000W007Join_1_2 Leaf000W007Join_1_3

private theorem Leaf000W007Join_3_0 : Block grid 0 7 0 448 22328 :=
  SexticBands.join (i:=0) (j:=192) (k:=448) (u:=15419) (v:=6909) Leaf000W007Join_2_0 Leaf000W007Join_2_1

private theorem Leaf000W007Join_4_0 : Block grid 0 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=448) (k:=512) (u:=22328) (v:=8129) Leaf000W007Join_3_0 Leaf000W007Join_0_8

theorem leaf000_007 : Covered grid 30457 0 7 :=
  .leaf 0 7 30457 (by decide) (by decide) Leaf000W007Join_4_0

end EHP.Certificates.SexticBands.ThreeQuarters

module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A043W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf043W007Join_0_0 : Block grid 43 7 0 64 7888 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4108) (v:=3780) blockA043W007R000 blockA043W007R032

private theorem Leaf043W007Join_0_1 : Block grid 43 7 64 128 5749 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2387) (v:=3362) blockA043W007R064 blockA043W007R096

private theorem Leaf043W007Join_0_2 : Block grid 43 7 128 192 3808 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3315) (v:=493) blockA043W007R128 blockA043W007R160

private theorem Leaf043W007Join_0_3 : Block grid 43 7 192 256 331 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=331) blockA043W007R192 blockA043W007R224

private theorem Leaf043W007Join_0_4 : Block grid 43 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA043W007R256 blockA043W007R288

private theorem Leaf043W007Join_0_5 : Block grid 43 7 320 384 2567 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=397) (v:=2170) blockA043W007R320 blockA043W007R352

private theorem Leaf043W007Join_0_6 : Block grid 43 7 384 448 2105 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=627) (v:=1478) blockA043W007R384 blockA043W007R416

private theorem Leaf043W007Join_0_7 : Block grid 43 7 448 512 8009 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4074) (v:=3935) blockA043W007R448 blockA043W007R480

private theorem Leaf043W007Join_1_0 : Block grid 43 7 0 128 13637 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7888) (v:=5749) Leaf043W007Join_0_0 Leaf043W007Join_0_1

private theorem Leaf043W007Join_1_1 : Block grid 43 7 128 256 4139 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3808) (v:=331) Leaf043W007Join_0_2 Leaf043W007Join_0_3

private theorem Leaf043W007Join_1_2 : Block grid 43 7 256 384 2567 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2567) Leaf043W007Join_0_4 Leaf043W007Join_0_5

private theorem Leaf043W007Join_1_3 : Block grid 43 7 384 512 10114 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=2105) (v:=8009) Leaf043W007Join_0_6 Leaf043W007Join_0_7

private theorem Leaf043W007Join_2_0 : Block grid 43 7 0 256 17776 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13637) (v:=4139) Leaf043W007Join_1_0 Leaf043W007Join_1_1

private theorem Leaf043W007Join_2_1 : Block grid 43 7 256 512 12681 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2567) (v:=10114) Leaf043W007Join_1_2 Leaf043W007Join_1_3

private theorem Leaf043W007Join_3_0 : Block grid 43 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=17776) (v:=12681) Leaf043W007Join_2_0 Leaf043W007Join_2_1

theorem leaf043_007 : Covered grid 30457 43 7 :=
  .leaf 43 7 30457 (by decide) (by decide) Leaf043W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A050W007R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf050W007Join_0_0 : Block grid 50 7 0 64 7793 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4065) (v:=3728) blockA050W007R000 blockA050W007R032

private theorem Leaf050W007Join_0_1 : Block grid 50 7 64 128 6037 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2576) (v:=3461) blockA050W007R064 blockA050W007R096

private theorem Leaf050W007Join_0_2 : Block grid 50 7 128 192 3876 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3380) (v:=496) blockA050W007R128 blockA050W007R160

private theorem Leaf050W007Join_0_3 : Block grid 50 7 192 256 470 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=470) blockA050W007R192 blockA050W007R224

private theorem Leaf050W007Join_0_4 : Block grid 50 7 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA050W007R256 blockA050W007R288

private theorem Leaf050W007Join_0_5 : Block grid 50 7 320 384 2404 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=383) (v:=2021) blockA050W007R320 blockA050W007R352

private theorem Leaf050W007Join_0_6 : Block grid 50 7 384 448 1917 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=429) (v:=1488) blockA050W007R384 blockA050W007R416

private theorem Leaf050W007Join_0_7 : Block grid 50 7 448 512 7960 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4065) (v:=3895) blockA050W007R448 blockA050W007R480

private theorem Leaf050W007Join_1_0 : Block grid 50 7 0 128 13830 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7793) (v:=6037) Leaf050W007Join_0_0 Leaf050W007Join_0_1

private theorem Leaf050W007Join_1_1 : Block grid 50 7 128 256 4346 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3876) (v:=470) Leaf050W007Join_0_2 Leaf050W007Join_0_3

private theorem Leaf050W007Join_1_2 : Block grid 50 7 256 384 2404 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2404) Leaf050W007Join_0_4 Leaf050W007Join_0_5

private theorem Leaf050W007Join_1_3 : Block grid 50 7 384 512 9877 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1917) (v:=7960) Leaf050W007Join_0_6 Leaf050W007Join_0_7

private theorem Leaf050W007Join_2_0 : Block grid 50 7 0 256 18176 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=13830) (v:=4346) Leaf050W007Join_1_0 Leaf050W007Join_1_1

private theorem Leaf050W007Join_2_1 : Block grid 50 7 256 512 12281 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2404) (v:=9877) Leaf050W007Join_1_2 Leaf050W007Join_1_3

private theorem Leaf050W007Join_3_0 : Block grid 50 7 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=18176) (v:=12281) Leaf050W007Join_2_0 Leaf050W007Join_2_1

theorem leaf050_007 : Covered grid 30457 50 7 :=
  .leaf 50 7 30457 (by decide) (by decide) Leaf050W007Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

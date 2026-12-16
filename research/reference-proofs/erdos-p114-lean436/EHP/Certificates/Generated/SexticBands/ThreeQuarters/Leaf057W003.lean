module

public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R000
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R032
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R064
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R096
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R128
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R160
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R192
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R224
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R256
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R288
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R320
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R352
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R384
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R416
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R448
public import EHP.Certificates.Generated.SexticBands.ThreeQuarters.A057W003R480

@[expose] public section
namespace EHP.Certificates.SexticBands.ThreeQuarters

set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 60000

private theorem Leaf057W003Join_0_0 : Block grid 57 3 0 64 7649 :=
  SexticBands.join (i:=0) (j:=32) (k:=64) (u:=4012) (v:=3637) blockA057W003R000 blockA057W003R032

private theorem Leaf057W003Join_0_1 : Block grid 57 3 64 128 6380 :=
  SexticBands.join (i:=64) (j:=96) (k:=128) (u:=2850) (v:=3530) blockA057W003R064 blockA057W003R096

private theorem Leaf057W003Join_0_2 : Block grid 57 3 128 192 3875 :=
  SexticBands.join (i:=128) (j:=160) (k:=192) (u:=3382) (v:=493) blockA057W003R128 blockA057W003R160

private theorem Leaf057W003Join_0_3 : Block grid 57 3 192 256 622 :=
  SexticBands.join (i:=192) (j:=224) (k:=256) (u:=0) (v:=622) blockA057W003R192 blockA057W003R224

private theorem Leaf057W003Join_0_4 : Block grid 57 3 256 320 0 :=
  SexticBands.join (i:=256) (j:=288) (k:=320) (u:=0) (v:=0) blockA057W003R256 blockA057W003R288

private theorem Leaf057W003Join_0_5 : Block grid 57 3 320 384 2294 :=
  SexticBands.join (i:=320) (j:=352) (k:=384) (u:=372) (v:=1922) blockA057W003R320 blockA057W003R352

private theorem Leaf057W003Join_0_6 : Block grid 57 3 384 448 1811 :=
  SexticBands.join (i:=384) (j:=416) (k:=448) (u:=342) (v:=1469) blockA057W003R384 blockA057W003R416

private theorem Leaf057W003Join_0_7 : Block grid 57 3 448 512 7826 :=
  SexticBands.join (i:=448) (j:=480) (k:=512) (u:=4013) (v:=3813) blockA057W003R448 blockA057W003R480

private theorem Leaf057W003Join_1_0 : Block grid 57 3 0 128 14029 :=
  SexticBands.join (i:=0) (j:=64) (k:=128) (u:=7649) (v:=6380) Leaf057W003Join_0_0 Leaf057W003Join_0_1

private theorem Leaf057W003Join_1_1 : Block grid 57 3 128 256 4497 :=
  SexticBands.join (i:=128) (j:=192) (k:=256) (u:=3875) (v:=622) Leaf057W003Join_0_2 Leaf057W003Join_0_3

private theorem Leaf057W003Join_1_2 : Block grid 57 3 256 384 2294 :=
  SexticBands.join (i:=256) (j:=320) (k:=384) (u:=0) (v:=2294) Leaf057W003Join_0_4 Leaf057W003Join_0_5

private theorem Leaf057W003Join_1_3 : Block grid 57 3 384 512 9637 :=
  SexticBands.join (i:=384) (j:=448) (k:=512) (u:=1811) (v:=7826) Leaf057W003Join_0_6 Leaf057W003Join_0_7

private theorem Leaf057W003Join_2_0 : Block grid 57 3 0 256 18526 :=
  SexticBands.join (i:=0) (j:=128) (k:=256) (u:=14029) (v:=4497) Leaf057W003Join_1_0 Leaf057W003Join_1_1

private theorem Leaf057W003Join_2_1 : Block grid 57 3 256 512 11931 :=
  SexticBands.join (i:=256) (j:=384) (k:=512) (u:=2294) (v:=9637) Leaf057W003Join_1_2 Leaf057W003Join_1_3

private theorem Leaf057W003Join_3_0 : Block grid 57 3 0 512 30457 :=
  SexticBands.join (i:=0) (j:=256) (k:=512) (u:=18526) (v:=11931) Leaf057W003Join_2_0 Leaf057W003Join_2_1

theorem leaf057_003 : Covered grid 30457 57 3 :=
  .leaf 57 3 30457 (by decide) (by decide) Leaf057W003Join_3_0

end EHP.Certificates.SexticBands.ThreeQuarters

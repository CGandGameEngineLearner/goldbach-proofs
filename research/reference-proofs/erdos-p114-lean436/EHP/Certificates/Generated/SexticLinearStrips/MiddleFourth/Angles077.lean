module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles073
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11011111 : Box 224 32 360 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,360,24⟩ radix rowTop055 rowLow057 rowTop055_ok rowLow057_ok (by decide +kernel)

theorem box111000000 : Box 192 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,384,12⟩ radix rowTop047 rowLow063 rowTop047_ok rowLow063_ok (by decide +kernel)

theorem box111000001 : Box 192 32 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,396,12⟩ radix rowTop047 rowLow066 rowTop047_ok rowLow066_ok (by decide +kernel)

theorem box111000010 : Box 224 32 384 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,384,12⟩ radix rowTop055 rowLow063 rowTop055_ok rowLow063_ok (by decide +kernel)

theorem box111000011 : Box 224 32 396 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,396,12⟩ radix rowTop055 rowLow066 rowTop055_ok rowLow066_ok (by decide +kernel)

theorem box111000100 : Box 192 32 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,408,12⟩ radix rowTop047 rowLow072 rowTop047_ok rowLow072_ok (by decide +kernel)

theorem box1110001010 : Box 192 16 420 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,420,12⟩ radix rowTop046 rowLow079 rowTop046_ok rowLow079_ok (by decide +kernel)

theorem box1110001011 : Box 208 16 420 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,420,12⟩ radix rowTop051 rowLow079 rowTop051_ok rowLow079_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles074
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box111000110 : Box 224 32 408 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,408,12⟩ radix rowTop055 rowLow072 rowTop055_ok rowLow072_ok (by decide +kernel)

theorem box111000111 : Box 224 32 420 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,420,12⟩ radix rowTop055 rowLow079 rowTop055_ok rowLow079_ok (by decide +kernel)

theorem box1110010000 : Box 192 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,432,12⟩ radix rowTop046 rowLow083 rowTop046_ok rowLow083_ok (by decide +kernel)

theorem box1110010001 : Box 208 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,432,12⟩ radix rowTop051 rowLow083 rowTop051_ok rowLow083_ok (by decide +kernel)

theorem box1110010010 : Box 192 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,444,12⟩ radix rowTop046 rowLow085 rowTop046_ok rowLow085_ok (by decide +kernel)

theorem box1110010011 : Box 208 16 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,444,12⟩ radix rowTop051 rowLow085 rowTop051_ok rowLow085_ok (by decide +kernel)

theorem box111001010 : Box 192 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,456,24⟩ radix rowTop046 rowLow087 rowTop046_ok rowLow087_ok (by decide +kernel)

theorem box111001011 : Box 208 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,456,24⟩ radix rowTop051 rowLow087 rowTop051_ok rowLow087_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles027
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010001110100 : Box 112 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,408,6⟩ radix rowTop027 rowLow071 rowTop027_ok rowLow071_ok (by decide +kernel)

theorem box010001110101 : Box 120 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,408,6⟩ radix rowTop029 rowLow071 rowTop029_ok rowLow071_ok (by decide +kernel)

theorem box010001110110 : Box 112 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,8,414,6⟩ radix rowTop027 rowLow075 rowTop027_ok rowLow075_ok (by decide +kernel)

theorem box010001110111 : Box 120 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨120,8,414,6⟩ radix rowTop029 rowLow075 rowTop029_ok rowLow075_ok (by decide +kernel)

theorem box0100011110000 : Box 96 8 420 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,420,3⟩ radix rowTop023 rowLow077 rowTop023_ok rowLow077_ok (by decide +kernel)

theorem box0100011110001 : Box 96 8 423 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,423,3⟩ radix rowTop023 rowLow080 rowTop023_ok rowLow080_ok (by decide +kernel)

theorem box0100011110010 : Box 104 8 420 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,420,3⟩ radix rowTop026 rowLow077 rowTop026_ok rowLow077_ok (by decide +kernel)

theorem box0100011110011 : Box 104 8 423 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,423,3⟩ radix rowTop026 rowLow080 rowTop026_ok rowLow080_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

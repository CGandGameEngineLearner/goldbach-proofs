module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles026
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100011011100 : Box 88 8 420 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,420,3⟩ radix rowTop022 rowLow077 rowTop022_ok rowLow077_ok (by decide +kernel)

theorem box0100011011101 : Box 88 8 423 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,423,3⟩ radix rowTop022 rowLow080 rowTop022_ok rowLow080_ok (by decide +kernel)

theorem box010001101111 : Box 88 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,426,6⟩ radix rowTop022 rowLow081 rowTop022_ok rowLow081_ok (by decide +kernel)

theorem box010001110000 : Box 96 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,408,6⟩ radix rowTop023 rowLow071 rowTop023_ok rowLow071_ok (by decide +kernel)

theorem box010001110001 : Box 104 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,408,6⟩ radix rowTop026 rowLow071 rowTop026_ok rowLow071_ok (by decide +kernel)

theorem box0100011100100 : Box 96 8 414 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,414,3⟩ radix rowTop023 rowLow074 rowTop023_ok rowLow074_ok (by decide +kernel)

theorem box0100011100101 : Box 96 8 417 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,8,417,3⟩ radix rowTop023 rowLow076 rowTop023_ok rowLow076_ok (by decide +kernel)

theorem box010001110011 : Box 104 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,414,6⟩ radix rowTop026 rowLow075 rowTop026_ok rowLow075_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

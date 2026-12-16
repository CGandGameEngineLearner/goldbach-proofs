module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles024
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100011000101 : Box 64 8 417 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,417,3⟩ radix rowTop015 rowLow076 rowTop015_ok rowLow076_ok (by decide +kernel)

theorem box0100011000110 : Box 72 8 414 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,414,3⟩ radix rowTop019 rowLow074 rowTop019_ok rowLow074_ok (by decide +kernel)

theorem box0100011000111 : Box 72 8 417 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,417,3⟩ radix rowTop019 rowLow076 rowTop019_ok rowLow076_ok (by decide +kernel)

theorem box0100011001000 : Box 80 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,408,3⟩ radix rowTop020 rowLow070 rowTop020_ok rowLow070_ok (by decide +kernel)

theorem box0100011001001 : Box 80 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,411,3⟩ radix rowTop020 rowLow073 rowTop020_ok rowLow073_ok (by decide +kernel)

theorem box010001100101 : Box 88 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,408,6⟩ radix rowTop022 rowLow071 rowTop022_ok rowLow071_ok (by decide +kernel)

theorem box0100011001100 : Box 80 8 414 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,414,3⟩ radix rowTop020 rowLow074 rowTop020_ok rowLow074_ok (by decide +kernel)

theorem box0100011001101 : Box 80 8 417 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,417,3⟩ radix rowTop020 rowLow076 rowTop020_ok rowLow076_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

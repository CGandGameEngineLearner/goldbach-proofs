module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles025
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100011001110 : Box 88 8 414 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,414,3⟩ radix rowTop022 rowLow074 rowTop022_ok rowLow074_ok (by decide +kernel)

theorem box0100011001111 : Box 88 8 417 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨88,8,417,3⟩ radix rowTop022 rowLow076 rowTop022_ok rowLow076_ok (by decide +kernel)

theorem box010001101000 : Box 64 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,420,6⟩ radix rowTop015 rowLow078 rowTop015_ok rowLow078_ok (by decide +kernel)

theorem box010001101001 : Box 72 8 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,420,6⟩ radix rowTop019 rowLow078 rowTop019_ok rowLow078_ok (by decide +kernel)

theorem box01000110101 : Box 64 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,426,6⟩ radix rowTop016 rowLow081 rowTop016_ok rowLow081_ok (by decide +kernel)

theorem box0100011011000 : Box 80 8 420 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,420,3⟩ radix rowTop020 rowLow077 rowTop020_ok rowLow077_ok (by decide +kernel)

theorem box0100011011001 : Box 80 8 423 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,423,3⟩ radix rowTop020 rowLow080 rowTop020_ok rowLow080_ok (by decide +kernel)

theorem box010001101101 : Box 80 8 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,8,426,6⟩ radix rowTop020 rowLow081 rowTop020_ok rowLow081_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles045
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001001101001 : Box 176 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,219,3⟩ radix rowTop042 rowLow024 rowTop042_ok rowLow024_ok (by decide +kernel)

theorem box100100110101 : Box 184 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,216,6⟩ radix rowTop044 rowLow022 rowTop044_ok rowLow022_ok (by decide +kernel)

theorem box1001001101100 : Box 176 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,222,3⟩ radix rowTop042 rowLow025 rowTop042_ok rowLow025_ok (by decide +kernel)

theorem box1001001101101 : Box 176 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,225,3⟩ radix rowTop042 rowLow027 rowTop042_ok rowLow027_ok (by decide +kernel)

theorem box1001001101110 : Box 184 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,222,3⟩ radix rowTop044 rowLow025 rowTop044_ok rowLow025_ok (by decide +kernel)

theorem box1001001101111 : Box 184 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨184,8,225,3⟩ radix rowTop044 rowLow027 rowTop044_ok rowLow027_ok (by decide +kernel)

theorem box100100111000 : Box 160 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,228,6⟩ radix rowTop038 rowLow029 rowTop038_ok rowLow029_ok (by decide +kernel)

theorem box100100111001 : Box 168 8 228 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,228,6⟩ radix rowTop041 rowLow029 rowTop041_ok rowLow029_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles044
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1001001100001 : Box 160 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,219,3⟩ radix rowTop038 rowLow024 rowTop038_ok rowLow024_ok (by decide +kernel)

theorem box1001001100010 : Box 168 8 216 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,216,3⟩ radix rowTop041 rowLow021 rowTop041_ok rowLow021_ok (by decide +kernel)

theorem box1001001100011 : Box 168 8 219 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,219,3⟩ radix rowTop041 rowLow024 rowTop041_ok rowLow024_ok (by decide +kernel)

theorem box1001001100100 : Box 160 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,222,3⟩ radix rowTop038 rowLow025 rowTop038_ok rowLow025_ok (by decide +kernel)

theorem box1001001100101 : Box 160 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,8,225,3⟩ radix rowTop038 rowLow027 rowTop038_ok rowLow027_ok (by decide +kernel)

theorem box1001001100110 : Box 168 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,222,3⟩ radix rowTop041 rowLow025 rowTop041_ok rowLow025_ok (by decide +kernel)

theorem box1001001100111 : Box 168 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨168,8,225,3⟩ radix rowTop041 rowLow027 rowTop041_ok rowLow027_ok (by decide +kernel)

theorem box1001001101000 : Box 176 8 216 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,8,216,3⟩ radix rowTop042 rowLow021 rowTop042_ok rowLow021_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

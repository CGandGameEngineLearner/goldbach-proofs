module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles019
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100001100010 : Box 40 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,408,3⟩ radix rowTop011 rowLow070 rowTop011_ok rowLow070_ok (by decide +kernel)

theorem box0100001100011 : Box 40 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨40,8,411,3⟩ radix rowTop011 rowLow073 rowTop011_ok rowLow073_ok (by decide +kernel)

theorem box01000011001 : Box 32 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,414,6⟩ radix rowTop009 rowLow075 rowTop009_ok rowLow075_ok (by decide +kernel)

theorem box0100001101000 : Box 48 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,408,3⟩ radix rowTop012 rowLow070 rowTop012_ok rowLow070_ok (by decide +kernel)

theorem box0100001101001 : Box 48 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,411,3⟩ radix rowTop012 rowLow073 rowTop012_ok rowLow073_ok (by decide +kernel)

theorem box0100001101010 : Box 56 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,408,3⟩ radix rowTop014 rowLow070 rowTop014_ok rowLow070_ok (by decide +kernel)

theorem box0100001101011 : Box 56 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨56,8,411,3⟩ radix rowTop014 rowLow073 rowTop014_ok rowLow073_ok (by decide +kernel)

theorem box010000110110 : Box 48 8 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,8,414,6⟩ radix rowTop012 rowLow075 rowTop012_ok rowLow075_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

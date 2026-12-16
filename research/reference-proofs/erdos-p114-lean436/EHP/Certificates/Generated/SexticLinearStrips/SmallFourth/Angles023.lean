module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles019
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100101111 : Box 96 32 234 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,234,6⟩ radix rowTop012 rowLow035 rowTop012_ok rowLow035_ok (by decide +kernel)

theorem box01001100000 : Box 128 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,216,6⟩ radix rowTop014 rowLow031 rowTop014_ok rowLow031_ok (by decide +kernel)

theorem box01001100001 : Box 144 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,216,6⟩ radix rowTop017 rowLow031 rowTop017_ok rowLow031_ok (by decide +kernel)

theorem box0100110001 : Box 128 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,222,6⟩ radix rowTop015 rowLow032 rowTop015_ok rowLow032_ok (by decide +kernel)

theorem box01001100100 : Box 160 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,216,6⟩ radix rowTop018 rowLow031 rowTop018_ok rowLow031_ok (by decide +kernel)

theorem box01001100101 : Box 176 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,216,6⟩ radix rowTop020 rowLow031 rowTop020_ok rowLow031_ok (by decide +kernel)

theorem box0100110011 : Box 160 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,222,6⟩ radix rowTop019 rowLow032 rowTop019_ok rowLow032_ok (by decide +kernel)

theorem box01001101000 : Box 192 16 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,216,6⟩ radix rowTop021 rowLow031 rowTop021_ok rowLow031_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

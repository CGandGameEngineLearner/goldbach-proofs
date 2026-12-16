module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles057
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10101100 : Box 128 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,528,24⟩ radix rowTop032 rowLow091 rowTop032_ok rowLow091_ok (by decide +kernel)

theorem box10101101 : Box 160 32 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,528,24⟩ radix rowTop040 rowLow091 rowTop040_ok rowLow091_ok (by decide +kernel)

theorem box10101110 : Box 128 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,552,24⟩ radix rowTop032 rowLow093 rowTop032_ok rowLow093_ok (by decide +kernel)

theorem box10101111 : Box 160 32 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,552,24⟩ radix rowTop040 rowLow093 rowTop040_ok rowLow093_ok (by decide +kernel)

theorem box10110000 : Box 128 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,576,24⟩ radix rowTop032 rowLow095 rowTop032_ok rowLow095_ok (by decide +kernel)

theorem box10110001 : Box 160 32 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,576,24⟩ radix rowTop040 rowLow095 rowTop040_ok rowLow095_ok (by decide +kernel)

theorem box10110010 : Box 128 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,600,24⟩ radix rowTop032 rowLow096 rowTop032_ok rowLow096_ok (by decide +kernel)

theorem box10110011 : Box 160 32 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,600,24⟩ radix rowTop040 rowLow096 rowTop040_ok rowLow096_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

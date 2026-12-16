module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles029
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow028
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow027
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010010001 : Box 0 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,444,12⟩ radix rowTop002 rowLow085 rowTop002_ok rowLow085_ok (by decide +kernel)

theorem box0100100100 : Box 32 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,432,12⟩ radix rowTop009 rowLow083 rowTop009_ok rowLow083_ok (by decide +kernel)

theorem box0100100101 : Box 48 16 432 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,432,12⟩ radix rowTop013 rowLow083 rowTop013_ok rowLow083_ok (by decide +kernel)

theorem box010010011 : Box 32 32 444 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,444,12⟩ radix rowTop010 rowLow085 rowTop010_ok rowLow085_ok (by decide +kernel)

theorem box010010100 : Box 0 32 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,456,12⟩ radix rowTop002 rowLow086 rowTop002_ok rowLow086_ok (by decide +kernel)

theorem box010010101 : Box 0 32 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,468,12⟩ radix rowTop002 rowLow088 rowTop002_ok rowLow088_ok (by decide +kernel)

theorem box010010110 : Box 32 32 456 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,456,12⟩ radix rowTop010 rowLow086 rowTop010_ok rowLow086_ok (by decide +kernel)

theorem box010010111 : Box 32 32 468 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,468,12⟩ radix rowTop010 rowLow088 rowTop010_ok rowLow088_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

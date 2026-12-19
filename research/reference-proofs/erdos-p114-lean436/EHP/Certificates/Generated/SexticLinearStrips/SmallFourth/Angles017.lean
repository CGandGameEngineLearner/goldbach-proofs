module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles013
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100000000 : Box 0 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,192,6⟩ radix rowTop001 rowLow025 rowTop001_ok rowLow025_ok (by decide +kernel)

theorem box0100000001 : Box 0 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,198,6⟩ radix rowTop001 rowLow027 rowTop001_ok rowLow027_ok (by decide +kernel)

theorem box0100000010 : Box 32 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,192,6⟩ radix rowTop005 rowLow025 rowTop005_ok rowLow025_ok (by decide +kernel)

theorem box0100000011 : Box 32 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,198,6⟩ radix rowTop005 rowLow027 rowTop005_ok rowLow027_ok (by decide +kernel)

theorem box0100000100 : Box 64 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,192,6⟩ radix rowTop008 rowLow025 rowTop008_ok rowLow025_ok (by decide +kernel)

theorem box0100000101 : Box 64 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,198,6⟩ radix rowTop008 rowLow027 rowTop008_ok rowLow027_ok (by decide +kernel)

theorem box0100000110 : Box 96 32 192 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,192,6⟩ radix rowTop012 rowLow025 rowTop012_ok rowLow025_ok (by decide +kernel)

theorem box0100000111 : Box 96 32 198 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,198,6⟩ radix rowTop012 rowLow027 rowTop012_ok rowLow027_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles036
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10001001011 : Box 80 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,414,6⟩ radix rowTop010 rowLow069 rowTop010_ok rowLow069_ok (by decide +kernel)

theorem box1000100110 : Box 96 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,408,6⟩ radix rowTop012 rowLow068 rowTop012_ok rowLow068_ok (by decide +kernel)

theorem box1000100111 : Box 96 32 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,414,6⟩ radix rowTop012 rowLow069 rowTop012_ok rowLow069_ok (by decide +kernel)

theorem box10001010000 : Box 0 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,420,6⟩ radix rowTop000 rowLow070 rowTop000_ok rowLow070_ok (by decide +kernel)

theorem box10001010001 : Box 16 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,420,6⟩ radix rowTop003 rowLow070 rowTop003_ok rowLow070_ok (by decide +kernel)

theorem box1000101001 : Box 0 32 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,426,6⟩ radix rowTop001 rowLow071 rowTop001_ok rowLow071_ok (by decide +kernel)

theorem box10001010100 : Box 32 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,420,6⟩ radix rowTop004 rowLow070 rowTop004_ok rowLow070_ok (by decide +kernel)

theorem box10001010101 : Box 48 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,420,6⟩ radix rowTop006 rowLow070 rowTop006_ok rowLow070_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

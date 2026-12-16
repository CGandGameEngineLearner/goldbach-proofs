module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles035
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000100000 : Box 0 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,408,6⟩ radix rowTop001 rowLow068 rowTop001_ok rowLow068_ok (by decide +kernel)

theorem box10001000010 : Box 0 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,414,6⟩ radix rowTop000 rowLow069 rowTop000_ok rowLow069_ok (by decide +kernel)

theorem box10001000011 : Box 16 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,414,6⟩ radix rowTop003 rowLow069 rowTop003_ok rowLow069_ok (by decide +kernel)

theorem box1000100010 : Box 32 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,408,6⟩ radix rowTop005 rowLow068 rowTop005_ok rowLow068_ok (by decide +kernel)

theorem box10001000110 : Box 32 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,414,6⟩ radix rowTop004 rowLow069 rowTop004_ok rowLow069_ok (by decide +kernel)

theorem box10001000111 : Box 48 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,414,6⟩ radix rowTop006 rowLow069 rowTop006_ok rowLow069_ok (by decide +kernel)

theorem box1000100100 : Box 64 32 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,408,6⟩ radix rowTop008 rowLow068 rowTop008_ok rowLow068_ok (by decide +kernel)

theorem box10001001010 : Box 64 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,414,6⟩ radix rowTop007 rowLow069 rowTop007_ok rowLow069_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

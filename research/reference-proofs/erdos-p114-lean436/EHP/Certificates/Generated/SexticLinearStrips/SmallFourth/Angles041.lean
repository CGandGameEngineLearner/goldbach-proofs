module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles037
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1000101011 : Box 32 32 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,426,6⟩ radix rowTop005 rowLow071 rowTop005_ok rowLow071_ok (by decide +kernel)

theorem box10001011000 : Box 64 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,420,6⟩ radix rowTop007 rowLow070 rowTop007_ok rowLow070_ok (by decide +kernel)

theorem box10001011001 : Box 80 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,420,6⟩ radix rowTop010 rowLow070 rowTop010_ok rowLow070_ok (by decide +kernel)

theorem box10001011010 : Box 64 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,426,6⟩ radix rowTop007 rowLow071 rowTop007_ok rowLow071_ok (by decide +kernel)

theorem box10001011011 : Box 80 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,426,6⟩ radix rowTop010 rowLow071 rowTop010_ok rowLow071_ok (by decide +kernel)

theorem box10001011100 : Box 96 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,420,6⟩ radix rowTop011 rowLow070 rowTop011_ok rowLow070_ok (by decide +kernel)

theorem box10001011101 : Box 112 16 420 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,420,6⟩ radix rowTop013 rowLow070 rowTop013_ok rowLow070_ok (by decide +kernel)

theorem box10001011110 : Box 96 16 426 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,426,6⟩ radix rowTop011 rowLow071 rowTop011_ok rowLow071_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

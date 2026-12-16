module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles017
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow011

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01000111011 : Box 208 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,210,6⟩ radix rowTop024 rowLow030 rowTop024_ok rowLow030_ok (by decide +kernel)

theorem box0100011110 : Box 224 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,204,12⟩ radix rowTop025 rowLow029 rowTop025_ok rowLow029_ok (by decide +kernel)

theorem box0100011111 : Box 240 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,204,12⟩ radix rowTop027 rowLow029 rowTop027_ok rowLow029_ok (by decide +kernel)

theorem box0100100000 : Box 0 32 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,216,6⟩ radix rowTop001 rowLow031 rowTop001_ok rowLow031_ok (by decide +kernel)

theorem box0100100001 : Box 0 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,222,6⟩ radix rowTop001 rowLow032 rowTop001_ok rowLow032_ok (by decide +kernel)

theorem box0100100010 : Box 32 32 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,216,6⟩ radix rowTop005 rowLow031 rowTop005_ok rowLow031_ok (by decide +kernel)

theorem box0100100011 : Box 32 32 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,222,6⟩ radix rowTop005 rowLow032 rowTop005_ok rowLow032_ok (by decide +kernel)

theorem box010010010 : Box 0 32 228 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,228,12⟩ radix rowTop001 rowLow034 rowTop001_ok rowLow034_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

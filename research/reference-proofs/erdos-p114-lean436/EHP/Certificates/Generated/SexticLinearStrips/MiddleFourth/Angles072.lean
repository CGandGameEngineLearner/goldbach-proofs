module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles068
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110101010001 : Box 232 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,240,6⟩ radix rowTop056 rowLow035 rowTop056_ok rowLow035_ok (by decide +kernel)

theorem box110101010010 : Box 224 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,246,6⟩ radix rowTop053 rowLow037 rowTop053_ok rowLow037_ok (by decide +kernel)

theorem box110101010011 : Box 232 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,246,6⟩ radix rowTop056 rowLow037 rowTop056_ok rowLow037_ok (by decide +kernel)

theorem box110101010100 : Box 240 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,240,6⟩ radix rowTop057 rowLow035 rowTop057_ok rowLow035_ok (by decide +kernel)

theorem box110101010101 : Box 248 8 240 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,240,6⟩ radix rowTop059 rowLow035 rowTop059_ok rowLow035_ok (by decide +kernel)

theorem box110101010110 : Box 240 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,246,6⟩ radix rowTop057 rowLow037 rowTop057_ok rowLow037_ok (by decide +kernel)

theorem box110101010111 : Box 248 8 246 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,246,6⟩ radix rowTop059 rowLow037 rowTop059_ok rowLow037_ok (by decide +kernel)

theorem box110101011000 : Box 224 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,252,6⟩ radix rowTop053 rowLow038 rowTop053_ok rowLow038_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

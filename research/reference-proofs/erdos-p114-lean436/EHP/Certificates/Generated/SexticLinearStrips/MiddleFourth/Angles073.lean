module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles069
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow014

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110101011001 : Box 232 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,252,6⟩ radix rowTop056 rowLow038 rowTop056_ok rowLow038_ok (by decide +kernel)

theorem box110101011010 : Box 224 8 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,8,258,6⟩ radix rowTop053 rowLow040 rowTop053_ok rowLow040_ok (by decide +kernel)

theorem box110101011011 : Box 232 8 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨232,8,258,6⟩ radix rowTop056 rowLow040 rowTop056_ok rowLow040_ok (by decide +kernel)

theorem box110101011100 : Box 240 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,252,6⟩ radix rowTop057 rowLow038 rowTop057_ok rowLow038_ok (by decide +kernel)

theorem box110101011101 : Box 248 8 252 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,252,6⟩ radix rowTop059 rowLow038 rowTop059_ok rowLow038_ok (by decide +kernel)

theorem box110101011110 : Box 240 8 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,8,258,6⟩ radix rowTop057 rowLow040 rowTop057_ok rowLow040_ok (by decide +kernel)

theorem box110101011111 : Box 248 8 258 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨248,8,258,6⟩ radix rowTop059 rowLow040 rowTop059_ok rowLow040_ok (by decide +kernel)

theorem box1101011000 : Box 192 16 264 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,264,12⟩ radix rowTop046 rowLow042 rowTop046_ok rowLow042_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

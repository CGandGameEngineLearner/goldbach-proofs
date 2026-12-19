module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles014
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow009
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow010
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100001000 : Box 0 32 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,204,6⟩ radix rowTop001 rowLow028 rowTop001_ok rowLow028_ok (by decide +kernel)

theorem box0100001001 : Box 0 32 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,210,6⟩ radix rowTop001 rowLow030 rowTop001_ok rowLow030_ok (by decide +kernel)

theorem box0100001010 : Box 32 32 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,204,6⟩ radix rowTop005 rowLow028 rowTop005_ok rowLow028_ok (by decide +kernel)

theorem box0100001011 : Box 32 32 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,210,6⟩ radix rowTop005 rowLow030 rowTop005_ok rowLow030_ok (by decide +kernel)

theorem box0100001100 : Box 64 32 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,204,6⟩ radix rowTop008 rowLow028 rowTop008_ok rowLow028_ok (by decide +kernel)

theorem box0100001101 : Box 64 32 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,210,6⟩ radix rowTop008 rowLow030 rowTop008_ok rowLow030_ok (by decide +kernel)

theorem box01000011100 : Box 96 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,204,6⟩ radix rowTop011 rowLow028 rowTop011_ok rowLow028_ok (by decide +kernel)

theorem box01000011101 : Box 112 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,204,6⟩ radix rowTop013 rowLow028 rowTop013_ok rowLow028_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

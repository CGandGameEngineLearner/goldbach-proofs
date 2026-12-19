module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles002
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow003

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001010011 : Box 160 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,54,6⟩ radix rowTop019 rowLow007 rowTop019_ok rowLow007_ok (by decide +kernel)

theorem box0001010100 : Box 192 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,48,6⟩ radix rowTop022 rowLow006 rowTop022_ok rowLow006_ok (by decide +kernel)

theorem box0001010101 : Box 192 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,54,6⟩ radix rowTop022 rowLow007 rowTop022_ok rowLow007_ok (by decide +kernel)

theorem box0001010110 : Box 224 32 48 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,48,6⟩ radix rowTop026 rowLow006 rowTop026_ok rowLow006_ok (by decide +kernel)

theorem box0001010111 : Box 224 32 54 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,54,6⟩ radix rowTop026 rowLow007 rowTop026_ok rowLow007_ok (by decide +kernel)

theorem box0001011000 : Box 128 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,60,6⟩ radix rowTop015 rowLow008 rowTop015_ok rowLow008_ok (by decide +kernel)

theorem box0001011001 : Box 128 32 66 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,66,6⟩ radix rowTop015 rowLow009 rowTop015_ok rowLow009_ok (by decide +kernel)

theorem box0001011010 : Box 160 32 60 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,60,6⟩ radix rowTop019 rowLow008 rowTop019_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

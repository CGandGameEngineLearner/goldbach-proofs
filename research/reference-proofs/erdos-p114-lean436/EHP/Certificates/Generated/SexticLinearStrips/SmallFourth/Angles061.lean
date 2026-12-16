module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles057
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11001000 : Box 0 64 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,600,12⟩ radix rowTop002 rowLow097 rowTop002_ok rowLow097_ok (by decide +kernel)

theorem box110010010 : Box 64 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,600,12⟩ radix rowTop008 rowLow097 rowTop008_ok rowLow097_ok (by decide +kernel)

theorem box110010011 : Box 96 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,600,12⟩ radix rowTop012 rowLow097 rowTop012_ok rowLow097_ok (by decide +kernel)

theorem box11001010 : Box 0 64 612 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,612,12⟩ radix rowTop002 rowLow098 rowTop002_ok rowLow098_ok (by decide +kernel)

theorem box11001011 : Box 64 64 612 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,612,12⟩ radix rowTop009 rowLow098 rowTop009_ok rowLow098_ok (by decide +kernel)

theorem box110011000 : Box 128 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,600,12⟩ radix rowTop015 rowLow097 rowTop015_ok rowLow097_ok (by decide +kernel)

theorem box110011001 : Box 160 32 600 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,600,12⟩ radix rowTop019 rowLow097 rowTop019_ok rowLow097_ok (by decide +kernel)

theorem box11001101 : Box 128 64 612 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,612,12⟩ radix rowTop016 rowLow098 rowTop016_ok rowLow098_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

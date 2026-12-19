module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box000110111 : Box 48 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,168,24⟩ radix rowTop013 rowLow013 rowTop013_ok rowLow013_ok (by decide +kernel)

theorem box00011100 : Box 64 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,144,24⟩ radix rowTop017 rowLow011 rowTop017_ok rowLow011_ok (by decide +kernel)

theorem box00011101 : Box 96 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,144,24⟩ radix rowTop025 rowLow011 rowTop025_ok rowLow011_ok (by decide +kernel)

theorem box000111100 : Box 64 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,16,168,24⟩ radix rowTop016 rowLow013 rowTop016_ok rowLow013_ok (by decide +kernel)

theorem box000111101 : Box 80 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨80,16,168,24⟩ radix rowTop021 rowLow013 rowTop021_ok rowLow013_ok (by decide +kernel)

theorem box0001111100 : Box 96 16 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,168,12⟩ radix rowTop024 rowLow012 rowTop024_ok rowLow012_ok (by decide +kernel)

theorem box0001111101 : Box 96 16 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,180,12⟩ radix rowTop024 rowLow014 rowTop024_ok rowLow014_ok (by decide +kernel)

theorem box0001111110 : Box 112 16 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,168,12⟩ radix rowTop028 rowLow012 rowTop028_ok rowLow012_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

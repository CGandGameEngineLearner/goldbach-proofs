module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles038
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10000111 : Box 160 32 72 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,72,24⟩ radix rowTop040 rowLow007 rowTop040_ok rowLow007_ok (by decide +kernel)

theorem box10001000 : Box 128 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,96,24⟩ radix rowTop032 rowLow009 rowTop032_ok rowLow009_ok (by decide +kernel)

theorem box10001001 : Box 160 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,96,24⟩ radix rowTop040 rowLow009 rowTop040_ok rowLow009_ok (by decide +kernel)

theorem box10001010 : Box 128 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,120,24⟩ radix rowTop032 rowLow010 rowTop032_ok rowLow010_ok (by decide +kernel)

theorem box10001011 : Box 160 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,120,24⟩ radix rowTop040 rowLow010 rowTop040_ok rowLow010_ok (by decide +kernel)

theorem box10001100 : Box 128 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,144,24⟩ radix rowTop032 rowLow011 rowTop032_ok rowLow011_ok (by decide +kernel)

theorem box10001101 : Box 160 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,144,24⟩ radix rowTop040 rowLow011 rowTop040_ok rowLow011_ok (by decide +kernel)

theorem box1000111000 : Box 128 16 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,168,12⟩ radix rowTop031 rowLow012 rowTop031_ok rowLow012_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles060
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110001111 : Box 224 32 84 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,84,12⟩ radix rowTop055 rowLow008 rowTop055_ok rowLow008_ok (by decide +kernel)

theorem box11001000 : Box 192 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,96,24⟩ radix rowTop047 rowLow009 rowTop047_ok rowLow009_ok (by decide +kernel)

theorem box11001001 : Box 224 32 96 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,96,24⟩ radix rowTop055 rowLow009 rowTop055_ok rowLow009_ok (by decide +kernel)

theorem box11001010 : Box 192 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,120,24⟩ radix rowTop047 rowLow010 rowTop047_ok rowLow010_ok (by decide +kernel)

theorem box11001011 : Box 224 32 120 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,120,24⟩ radix rowTop055 rowLow010 rowTop055_ok rowLow010_ok (by decide +kernel)

theorem box11001100 : Box 192 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,144,24⟩ radix rowTop047 rowLow011 rowTop047_ok rowLow011_ok (by decide +kernel)

theorem box11001101 : Box 224 32 144 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,144,24⟩ radix rowTop055 rowLow011 rowTop055_ok rowLow011_ok (by decide +kernel)

theorem box110011100 : Box 192 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,168,24⟩ radix rowTop046 rowLow013 rowTop046_ok rowLow013_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

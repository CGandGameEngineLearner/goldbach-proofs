module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles061
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110011101 : Box 208 16 168 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,168,24⟩ radix rowTop051 rowLow013 rowTop051_ok rowLow013_ok (by decide +kernel)

theorem box110011110 : Box 224 32 168 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,168,12⟩ radix rowTop055 rowLow012 rowTop055_ok rowLow012_ok (by decide +kernel)

theorem box110011111 : Box 224 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,180,12⟩ radix rowTop055 rowLow014 rowTop055_ok rowLow014_ok (by decide +kernel)

theorem box1101000000 : Box 192 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,192,12⟩ radix rowTop046 rowLow016 rowTop046_ok rowLow016_ok (by decide +kernel)

theorem box1101000001 : Box 208 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,192,12⟩ radix rowTop051 rowLow016 rowTop051_ok rowLow016_ok (by decide +kernel)

theorem box11010000100 : Box 192 16 204 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,204,6⟩ radix rowTop046 rowLow018 rowTop046_ok rowLow018_ok (by decide +kernel)

theorem box11010000101 : Box 192 16 210 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,16,210,6⟩ radix rowTop046 rowLow020 rowTop046_ok rowLow020_ok (by decide +kernel)

theorem box1101000011 : Box 208 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨208,16,204,12⟩ radix rowTop051 rowLow019 rowTop051_ok rowLow019_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

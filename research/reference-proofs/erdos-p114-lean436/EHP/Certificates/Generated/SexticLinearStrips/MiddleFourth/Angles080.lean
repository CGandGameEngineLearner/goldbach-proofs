module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles076
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow031
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11101010 : Box 192 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,504,24⟩ radix rowTop047 rowLow090 rowTop047_ok rowLow090_ok (by decide +kernel)

theorem box11101011 : Box 224 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,504,24⟩ radix rowTop055 rowLow090 rowTop055_ok rowLow090_ok (by decide +kernel)

theorem box1110110 : Box 192 64 528 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,528,24⟩ radix rowTop048 rowLow091 rowTop048_ok rowLow091_ok (by decide +kernel)

theorem box1110111 : Box 192 64 552 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,552,24⟩ radix rowTop048 rowLow093 rowTop048_ok rowLow093_ok (by decide +kernel)

theorem box1111000 : Box 192 64 576 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,576,24⟩ radix rowTop048 rowLow095 rowTop048_ok rowLow095_ok (by decide +kernel)

theorem box1111001 : Box 192 64 600 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,600,24⟩ radix rowTop048 rowLow096 rowTop048_ok rowLow096_ok (by decide +kernel)

theorem box1111010 : Box 192 64 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,624,24⟩ radix rowTop048 rowLow097 rowTop048_ok rowLow097_ok (by decide +kernel)

theorem box1111011 : Box 192 64 648 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,648,24⟩ radix rowTop048 rowLow098 rowTop048_ok rowLow098_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

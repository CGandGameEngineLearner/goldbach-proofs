module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles058
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop011
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1011010 : Box 128 64 624 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,624,24⟩ radix rowTop033 rowLow097 rowTop033_ok rowLow097_ok (by decide +kernel)

theorem box1011011 : Box 128 64 648 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,648,24⟩ radix rowTop033 rowLow098 rowTop033_ok rowLow098_ok (by decide +kernel)

theorem box1011100 : Box 128 64 672 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,672,24⟩ radix rowTop033 rowLow099 rowTop033_ok rowLow099_ok (by decide +kernel)

theorem box1011101 : Box 128 64 696 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,696,24⟩ radix rowTop033 rowLow101 rowTop033_ok rowLow101_ok (by decide +kernel)

theorem box1011110 : Box 128 64 720 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,720,24⟩ radix rowTop033 rowLow102 rowTop033_ok rowLow102_ok (by decide +kernel)

theorem box1011111 : Box 128 64 744 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,744,24⟩ radix rowTop033 rowLow104 rowTop033_ok rowLow104_ok (by decide +kernel)

theorem box11000000 : Box 192 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,0,24⟩ radix rowTop047 rowLow000 rowTop047_ok rowLow000_ok (by decide +kernel)

theorem box11000001 : Box 224 32 0 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,0,24⟩ radix rowTop055 rowLow000 rowTop055_ok rowLow000_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles077
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow034

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box1111100 : Box 192 32 672 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,32,672,48⟩ radix rowTop047 rowLow100 rowTop047_ok rowLow100_ok (by decide +kernel)

theorem box1111101 : Box 224 32 672 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,672,48⟩ radix rowTop055 rowLow100 rowTop055_ok rowLow100_ok (by decide +kernel)

theorem box1111110 : Box 192 64 720 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,720,24⟩ radix rowTop048 rowLow102 rowTop048_ok rowLow102_ok (by decide +kernel)

theorem box1111111 : Box 192 64 744 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,744,24⟩ radix rowTop048 rowLow104 rowTop048_ok rowLow104_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

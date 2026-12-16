module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles056
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop010
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow029
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop012
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop013
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop014
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow030

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101001100 : Box 128 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,16,456,24⟩ radix rowTop031 rowLow087 rowTop031_ok rowLow087_ok (by decide +kernel)

theorem box101001101 : Box 144 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨144,16,456,24⟩ radix rowTop036 rowLow087 rowTop036_ok rowLow087_ok (by decide +kernel)

theorem box101001110 : Box 160 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,16,456,24⟩ radix rowTop039 rowLow087 rowTop039_ok rowLow087_ok (by decide +kernel)

theorem box101001111 : Box 176 16 456 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨176,16,456,24⟩ radix rowTop043 rowLow087 rowTop043_ok rowLow087_ok (by decide +kernel)

theorem box10101000 : Box 128 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,480,24⟩ radix rowTop032 rowLow089 rowTop032_ok rowLow089_ok (by decide +kernel)

theorem box10101001 : Box 160 32 480 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,480,24⟩ radix rowTop040 rowLow089 rowTop040_ok rowLow089_ok (by decide +kernel)

theorem box10101010 : Box 128 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,32,504,24⟩ radix rowTop032 rowLow090 rowTop032_ok rowLow090_ok (by decide +kernel)

theorem box10101011 : Box 160 32 504 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨160,32,504,24⟩ radix rowTop040 rowLow090 rowTop040_ok rowLow090_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

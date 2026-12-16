module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles035
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box101001100 : Box 439 73 576 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,576,32⟩ radix rowTop036 rowLow020 rowTop036_ok rowLow020_ok (by decide +kernel)

theorem box101001101 : Box 439 73 608 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,608,32⟩ radix rowTop036 rowLow022 rowTop036_ok rowLow022_ok (by decide +kernel)

theorem box101001110 : Box 512 74 576 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,576,32⟩ radix rowTop043 rowLow020 rowTop043_ok rowLow020_ok (by decide +kernel)

theorem box101001111 : Box 512 74 608 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,608,32⟩ radix rowTop043 rowLow022 rowTop043_ok rowLow022_ok (by decide +kernel)

theorem box101010000 : Box 293 73 640 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,640,32⟩ radix rowTop025 rowLow023 rowTop025_ok rowLow023_ok (by decide +kernel)

theorem box101010001 : Box 293 73 672 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,672,32⟩ radix rowTop025 rowLow025 rowTop025_ok rowLow025_ok (by decide +kernel)

theorem box101010010 : Box 366 73 640 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,640,32⟩ radix rowTop031 rowLow023 rowTop031_ok rowLow023_ok (by decide +kernel)

theorem box101010011 : Box 366 73 672 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,672,32⟩ radix rowTop031 rowLow025 rowTop031_ok rowLow025_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

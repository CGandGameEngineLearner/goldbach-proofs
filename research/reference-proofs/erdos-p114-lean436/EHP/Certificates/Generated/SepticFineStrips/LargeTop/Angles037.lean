module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles033
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow007

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10011111111 : Box 549 37 496 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,496,16⟩ radix rowTop045 rowLow014 rowTop045_ok rowLow014_ok (by decide +kernel)

theorem box101000000 : Box 293 73 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,512,32⟩ radix rowTop025 rowLow016 rowTop025_ok rowLow016_ok (by decide +kernel)

theorem box101000001 : Box 293 73 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,544,32⟩ radix rowTop025 rowLow019 rowTop025_ok rowLow019_ok (by decide +kernel)

theorem box101000010 : Box 366 73 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,512,32⟩ radix rowTop031 rowLow016 rowTop031_ok rowLow016_ok (by decide +kernel)

theorem box101000011 : Box 366 73 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,544,32⟩ radix rowTop031 rowLow019 rowTop031_ok rowLow019_ok (by decide +kernel)

theorem box10100010 : Box 293 73 576 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,576,64⟩ radix rowTop025 rowLow021 rowTop025_ok rowLow021_ok (by decide +kernel)

theorem box101000110 : Box 366 73 576 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,576,32⟩ radix rowTop031 rowLow020 rowTop031_ok rowLow020_ok (by decide +kernel)

theorem box101000111 : Box 366 73 608 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,608,32⟩ radix rowTop031 rowLow022 rowTop031_ok rowLow022_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

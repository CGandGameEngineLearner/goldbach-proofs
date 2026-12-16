module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles011
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00110111100 : Box 219 37 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,864,16⟩ radix rowTop020 rowLow039 rowTop020_ok rowLow039_ok (by decide +kernel)

theorem box00110111101 : Box 219 37 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,880,16⟩ radix rowTop020 rowLow041 rowTop020_ok rowLow041_ok (by decide +kernel)

theorem box00110111110 : Box 256 37 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,864,16⟩ radix rowTop023 rowLow039 rowTop023_ok rowLow039_ok (by decide +kernel)

theorem box00110111111 : Box 256 37 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,880,16⟩ radix rowTop023 rowLow041 rowTop023_ok rowLow041_ok (by decide +kernel)

theorem box001110000 : Box 0 36 896 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,896,64⟩ radix rowTop000 rowLow044 rowTop000_ok rowLow044_ok (by decide +kernel)

theorem box001110001 : Box 36 37 896 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,896,64⟩ radix rowTop004 rowLow044 rowTop004_ok rowLow044_ok (by decide +kernel)

theorem box00111001 : Box 0 73 960 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,960,64⟩ radix rowTop001 rowLow051 rowTop001_ok rowLow051_ok (by decide +kernel)

theorem box001110100 : Box 73 36 896 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,896,64⟩ radix rowTop007 rowLow044 rowTop007_ok rowLow044_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

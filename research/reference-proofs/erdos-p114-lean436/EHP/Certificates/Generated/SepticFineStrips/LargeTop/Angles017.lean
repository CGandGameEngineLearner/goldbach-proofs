module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles013
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow016
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00111101001 : Box 219 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,912,16⟩ radix rowTop020 rowLow045 rowTop020_ok rowLow045_ok (by decide +kernel)

theorem box0011110101 : Box 219 37 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,928,32⟩ radix rowTop020 rowLow047 rowTop020_ok rowLow047_ok (by decide +kernel)

theorem box00111101100 : Box 256 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,896,16⟩ radix rowTop023 rowLow042 rowTop023_ok rowLow042_ok (by decide +kernel)

theorem box00111101101 : Box 256 37 912 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,912,16⟩ radix rowTop023 rowLow045 rowTop023_ok rowLow045_ok (by decide +kernel)

theorem box0011110111 : Box 256 37 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,928,32⟩ radix rowTop023 rowLow047 rowTop023_ok rowLow047_ok (by decide +kernel)

theorem box001111100 : Box 146 73 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,960,32⟩ radix rowTop014 rowLow050 rowTop014_ok rowLow050_ok (by decide +kernel)

theorem box001111101 : Box 146 73 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,992,32⟩ radix rowTop014 rowLow053 rowTop014_ok rowLow053_ok (by decide +kernel)

theorem box001111110 : Box 219 74 960 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,960,32⟩ radix rowTop021 rowLow050 rowTop021_ok rowLow050_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

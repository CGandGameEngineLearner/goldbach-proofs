module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles047
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow018
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow019

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10111111011 : Box 549 37 976 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,976,16⟩ radix rowTop045 rowLow052 rowTop045_ok rowLow052_ok (by decide +kernel)

theorem box1011111110 : Box 512 37 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,992,32⟩ radix rowTop042 rowLow053 rowTop042_ok rowLow053_ok (by decide +kernel)

theorem box1011111111 : Box 549 37 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,992,32⟩ radix rowTop045 rowLow053 rowTop045_ok rowLow053_ok (by decide +kernel)

theorem box110000000 : Box 293 73 1024 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1024,32⟩ radix rowTop025 rowLow054 rowTop025_ok rowLow054_ok (by decide +kernel)

theorem box110000001 : Box 293 73 1056 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1056,32⟩ radix rowTop025 rowLow056 rowTop025_ok rowLow056_ok (by decide +kernel)

theorem box110000010 : Box 366 73 1024 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1024,32⟩ radix rowTop031 rowLow054 rowTop031_ok rowLow054_ok (by decide +kernel)

theorem box110000011 : Box 366 73 1056 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1056,32⟩ radix rowTop031 rowLow056 rowTop031_ok rowLow056_ok (by decide +kernel)

theorem box11000010 : Box 293 73 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1088,64⟩ radix rowTop025 rowLow058 rowTop025_ok rowLow058_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

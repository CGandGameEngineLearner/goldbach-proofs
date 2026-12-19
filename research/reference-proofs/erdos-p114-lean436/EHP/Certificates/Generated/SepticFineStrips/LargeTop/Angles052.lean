module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles048
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow019
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow018
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box11000011 : Box 366 73 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨366,73,1088,64⟩ radix rowTop031 rowLow058 rowTop031_ok rowLow058_ok (by decide +kernel)

theorem box110001000 : Box 439 73 1024 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1024,32⟩ radix rowTop036 rowLow054 rowTop036_ok rowLow054_ok (by decide +kernel)

theorem box110001001 : Box 439 73 1056 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1056,32⟩ radix rowTop036 rowLow056 rowTop036_ok rowLow056_ok (by decide +kernel)

theorem box110001010 : Box 512 37 1024 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,37,1024,64⟩ radix rowTop042 rowLow055 rowTop042_ok rowLow055_ok (by decide +kernel)

theorem box110001011 : Box 549 37 1024 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨549,37,1024,64⟩ radix rowTop045 rowLow055 rowTop045_ok rowLow055_ok (by decide +kernel)

theorem box11000110 : Box 439 73 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,1088,64⟩ radix rowTop036 rowLow058 rowTop036_ok rowLow058_ok (by decide +kernel)

theorem box11000111 : Box 512 74 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,1088,64⟩ radix rowTop043 rowLow058 rowTop043_ok rowLow058_ok (by decide +kernel)

theorem box11001000 : Box 293 73 1152 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,1152,64⟩ radix rowTop025 rowLow061 rowTop025_ok rowLow061_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

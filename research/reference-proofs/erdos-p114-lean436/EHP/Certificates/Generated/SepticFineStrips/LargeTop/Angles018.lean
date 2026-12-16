module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles014
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow018
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow019
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001111111 : Box 219 74 992 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,992,32⟩ radix rowTop021 rowLow053 rowTop021_ok rowLow053_ok (by decide +kernel)

theorem box01000000 : Box 0 73 1024 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1024,64⟩ radix rowTop001 rowLow055 rowTop001_ok rowLow055_ok (by decide +kernel)

theorem box010000010 : Box 0 36 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1088,64⟩ radix rowTop000 rowLow058 rowTop000_ok rowLow058_ok (by decide +kernel)

theorem box010000011 : Box 36 37 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1088,64⟩ radix rowTop004 rowLow058 rowTop004_ok rowLow058_ok (by decide +kernel)

theorem box01000010 : Box 73 73 1024 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1024,64⟩ radix rowTop008 rowLow055 rowTop008_ok rowLow055_ok (by decide +kernel)

theorem box010000110 : Box 73 73 1088 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1088,32⟩ radix rowTop008 rowLow057 rowTop008_ok rowLow057_ok (by decide +kernel)

theorem box010000111 : Box 73 73 1120 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1120,32⟩ radix rowTop008 rowLow059 rowTop008_ok rowLow059_ok (by decide +kernel)

theorem box010001000 : Box 146 73 1024 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1024,32⟩ radix rowTop014 rowLow054 rowTop014_ok rowLow054_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

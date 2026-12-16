module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles015
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow018
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow019
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010001001 : Box 146 73 1056 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1056,32⟩ radix rowTop014 rowLow056 rowTop014_ok rowLow056_ok (by decide +kernel)

theorem box010001010 : Box 219 74 1024 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1024,32⟩ radix rowTop021 rowLow054 rowTop021_ok rowLow054_ok (by decide +kernel)

theorem box010001011 : Box 219 74 1056 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1056,32⟩ radix rowTop021 rowLow056 rowTop021_ok rowLow056_ok (by decide +kernel)

theorem box010001100 : Box 146 73 1088 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1088,32⟩ radix rowTop014 rowLow057 rowTop014_ok rowLow057_ok (by decide +kernel)

theorem box010001101 : Box 146 73 1120 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,1120,32⟩ radix rowTop014 rowLow059 rowTop014_ok rowLow059_ok (by decide +kernel)

theorem box01000111 : Box 219 74 1088 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,1088,64⟩ radix rowTop021 rowLow058 rowTop021_ok rowLow058_ok (by decide +kernel)

theorem box010010000 : Box 0 73 1152 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,1152,32⟩ radix rowTop001 rowLow060 rowTop001_ok rowLow060_ok (by decide +kernel)

theorem box0100100010 : Box 0 36 1184 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1184,32⟩ radix rowTop000 rowLow062 rowTop000_ok rowLow062_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

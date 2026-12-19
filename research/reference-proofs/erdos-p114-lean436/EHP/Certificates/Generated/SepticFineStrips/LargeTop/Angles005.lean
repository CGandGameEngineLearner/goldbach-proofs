module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles001
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00100001 : Box 73 73 512 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,512,64⟩ radix rowTop008 rowLow017 rowTop008_ok rowLow017_ok (by decide +kernel)

theorem box00100010 : Box 0 73 576 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,576,64⟩ radix rowTop001 rowLow021 rowTop001_ok rowLow021_ok (by decide +kernel)

theorem box00100011 : Box 73 73 576 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,576,64⟩ radix rowTop008 rowLow021 rowTop008_ok rowLow021_ok (by decide +kernel)

theorem box00100100 : Box 146 73 512 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,512,64⟩ radix rowTop014 rowLow017 rowTop014_ok rowLow017_ok (by decide +kernel)

theorem box001001010 : Box 219 74 512 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,512,32⟩ radix rowTop021 rowLow016 rowTop021_ok rowLow016_ok (by decide +kernel)

theorem box001001011 : Box 219 74 544 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,544,32⟩ radix rowTop021 rowLow019 rowTop021_ok rowLow019_ok (by decide +kernel)

theorem box00100110 : Box 146 73 576 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,576,64⟩ radix rowTop014 rowLow021 rowTop014_ok rowLow021_ok (by decide +kernel)

theorem box00100111 : Box 219 74 576 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,576,64⟩ radix rowTop021 rowLow021 rowTop021_ok rowLow021_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

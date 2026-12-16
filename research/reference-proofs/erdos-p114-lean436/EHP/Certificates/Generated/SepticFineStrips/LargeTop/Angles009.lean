module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles005
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00110000101 : Box 0 36 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,816,16⟩ radix rowTop000 rowLow035 rowTop000_ok rowLow035_ok (by decide +kernel)

theorem box00110000110 : Box 36 37 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,800,16⟩ radix rowTop004 rowLow033 rowTop004_ok rowLow033_ok (by decide +kernel)

theorem box00110000111 : Box 36 37 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,816,16⟩ radix rowTop004 rowLow035 rowTop004_ok rowLow035_ok (by decide +kernel)

theorem box00110001000 : Box 73 18 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,18,768,32⟩ radix rowTop006 rowLow030 rowTop006_ok rowLow030_ok (by decide +kernel)

theorem box00110001001 : Box 91 18 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨91,18,768,32⟩ radix rowTop009 rowLow030 rowTop009_ok rowLow030_ok (by decide +kernel)

theorem box00110001010 : Box 109 18 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,18,768,32⟩ radix rowTop010 rowLow030 rowTop010_ok rowLow030_ok (by decide +kernel)

theorem box00110001011 : Box 127 19 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨127,19,768,32⟩ radix rowTop012 rowLow030 rowTop012_ok rowLow030_ok (by decide +kernel)

theorem box001100011000 : Box 73 18 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,18,800,16⟩ radix rowTop006 rowLow033 rowTop006_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

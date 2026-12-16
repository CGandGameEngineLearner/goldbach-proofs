module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles006
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001100011001 : Box 91 18 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨91,18,800,16⟩ radix rowTop009 rowLow033 rowTop009_ok rowLow033_ok (by decide +kernel)

theorem box00110001101 : Box 73 36 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,816,16⟩ radix rowTop007 rowLow035 rowTop007_ok rowLow035_ok (by decide +kernel)

theorem box001100011100 : Box 109 18 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,18,800,16⟩ radix rowTop010 rowLow033 rowTop010_ok rowLow033_ok (by decide +kernel)

theorem box001100011101 : Box 127 19 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨127,19,800,16⟩ radix rowTop012 rowLow033 rowTop012_ok rowLow033_ok (by decide +kernel)

theorem box00110001111 : Box 109 37 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,816,16⟩ radix rowTop011 rowLow035 rowTop011_ok rowLow035_ok (by decide +kernel)

theorem box0011001000 : Box 0 36 832 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,832,32⟩ radix rowTop000 rowLow037 rowTop000_ok rowLow037_ok (by decide +kernel)

theorem box00110010010 : Box 36 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,832,16⟩ radix rowTop004 rowLow036 rowTop004_ok rowLow036_ok (by decide +kernel)

theorem box00110010011 : Box 36 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,848,16⟩ radix rowTop004 rowLow038 rowTop004_ok rowLow038_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

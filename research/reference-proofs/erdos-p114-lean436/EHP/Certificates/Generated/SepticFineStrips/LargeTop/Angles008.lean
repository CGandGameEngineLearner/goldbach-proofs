module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles004
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001011110 : Box 219 74 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,704,32⟩ radix rowTop021 rowLow026 rowTop021_ok rowLow026_ok (by decide +kernel)

theorem box001011111 : Box 219 74 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,736,32⟩ radix rowTop021 rowLow028 rowTop021_ok rowLow028_ok (by decide +kernel)

theorem box00110000000 : Box 0 36 768 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,768,16⟩ radix rowTop000 rowLow029 rowTop000_ok rowLow029_ok (by decide +kernel)

theorem box00110000001 : Box 0 36 784 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,784,16⟩ radix rowTop000 rowLow032 rowTop000_ok rowLow032_ok (by decide +kernel)

theorem box00110000010 : Box 36 37 768 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,768,16⟩ radix rowTop004 rowLow029 rowTop004_ok rowLow029_ok (by decide +kernel)

theorem box001100000110 : Box 36 18 784 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,18,784,16⟩ radix rowTop003 rowLow032 rowTop003_ok rowLow032_ok (by decide +kernel)

theorem box001100000111 : Box 54 19 784 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨54,19,784,16⟩ radix rowTop005 rowLow032 rowTop005_ok rowLow032_ok (by decide +kernel)

theorem box00110000100 : Box 0 36 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,800,16⟩ radix rowTop000 rowLow033 rowTop000_ok rowLow033_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

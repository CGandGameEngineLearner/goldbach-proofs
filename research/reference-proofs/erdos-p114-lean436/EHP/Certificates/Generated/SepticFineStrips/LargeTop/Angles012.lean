module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles008
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0011010000 : Box 146 36 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,768,32⟩ radix rowTop013 rowLow030 rowTop013_ok rowLow030_ok (by decide +kernel)

theorem box00110100010 : Box 146 36 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,800,16⟩ radix rowTop013 rowLow033 rowTop013_ok rowLow033_ok (by decide +kernel)

theorem box00110100011 : Box 146 36 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,816,16⟩ radix rowTop013 rowLow035 rowTop013_ok rowLow035_ok (by decide +kernel)

theorem box0011010010 : Box 182 37 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,768,32⟩ radix rowTop017 rowLow030 rowTop017_ok rowLow030_ok (by decide +kernel)

theorem box00110100110 : Box 182 37 800 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,800,16⟩ radix rowTop017 rowLow033 rowTop017_ok rowLow033_ok (by decide +kernel)

theorem box001101001110 : Box 182 18 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,18,816,16⟩ radix rowTop016 rowLow035 rowTop016_ok rowLow035_ok (by decide +kernel)

theorem box001101001111 : Box 200 19 816 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨200,19,816,16⟩ radix rowTop018 rowLow035 rowTop018_ok rowLow035_ok (by decide +kernel)

theorem box0011010100 : Box 219 37 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,768,32⟩ radix rowTop020 rowLow030 rowTop020_ok rowLow030_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles012
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow015
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow017
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0011101010 : Box 109 37 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,896,32⟩ radix rowTop011 rowLow043 rowTop011_ok rowLow043_ok (by decide +kernel)

theorem box0011101011 : Box 109 37 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,928,32⟩ radix rowTop011 rowLow047 rowTop011_ok rowLow047_ok (by decide +kernel)

theorem box00111011 : Box 73 73 960 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,960,64⟩ radix rowTop008 rowLow051 rowTop008_ok rowLow051_ok (by decide +kernel)

theorem box0011110000 : Box 146 36 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,896,32⟩ radix rowTop013 rowLow043 rowTop013_ok rowLow043_ok (by decide +kernel)

theorem box0011110001 : Box 146 36 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,928,32⟩ radix rowTop013 rowLow047 rowTop013_ok rowLow047_ok (by decide +kernel)

theorem box0011110010 : Box 182 37 896 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,896,32⟩ radix rowTop017 rowLow043 rowTop017_ok rowLow043_ok (by decide +kernel)

theorem box0011110011 : Box 182 37 928 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,928,32⟩ radix rowTop017 rowLow047 rowTop017_ok rowLow047_ok (by decide +kernel)

theorem box00111101000 : Box 219 37 896 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,896,16⟩ radix rowTop020 rowLow042 rowTop020_ok rowLow042_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box000110101 : Box 0 73 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,480,32⟩ radix rowTop001 rowLow013 rowTop001_ok rowLow013_ok (by decide +kernel)

theorem box000110110 : Box 73 73 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,448,32⟩ radix rowTop008 rowLow010 rowTop008_ok rowLow010_ok (by decide +kernel)

theorem box000110111 : Box 73 73 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,480,32⟩ radix rowTop008 rowLow013 rowTop008_ok rowLow013_ok (by decide +kernel)

theorem box000111000 : Box 146 36 384 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,384,64⟩ radix rowTop013 rowLow007 rowTop013_ok rowLow007_ok (by decide +kernel)

theorem box0001110010 : Box 182 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,384,32⟩ radix rowTop017 rowLow006 rowTop017_ok rowLow006_ok (by decide +kernel)

theorem box0001110011 : Box 182 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,416,32⟩ radix rowTop017 rowLow008 rowTop017_ok rowLow008_ok (by decide +kernel)

theorem box0001110100 : Box 219 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,384,32⟩ radix rowTop020 rowLow006 rowTop020_ok rowLow006_ok (by decide +kernel)

theorem box0001110101 : Box 219 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,416,32⟩ radix rowTop020 rowLow008 rowTop020_ok rowLow008_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

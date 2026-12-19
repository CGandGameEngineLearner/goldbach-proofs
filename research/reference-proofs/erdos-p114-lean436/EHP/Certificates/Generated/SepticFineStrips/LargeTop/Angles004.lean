module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles000
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001110110 : Box 256 37 384 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,384,32⟩ radix rowTop023 rowLow006 rowTop023_ok rowLow006_ok (by decide +kernel)

theorem box0001110111 : Box 256 37 416 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,416,32⟩ radix rowTop023 rowLow008 rowTop023_ok rowLow008_ok (by decide +kernel)

theorem box000111100 : Box 146 73 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,448,32⟩ radix rowTop014 rowLow010 rowTop014_ok rowLow010_ok (by decide +kernel)

theorem box000111101 : Box 146 73 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,480,32⟩ radix rowTop014 rowLow013 rowTop014_ok rowLow013_ok (by decide +kernel)

theorem box0001111100 : Box 219 37 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,448,32⟩ radix rowTop020 rowLow010 rowTop020_ok rowLow010_ok (by decide +kernel)

theorem box0001111101 : Box 256 37 448 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,448,32⟩ radix rowTop023 rowLow010 rowTop023_ok rowLow010_ok (by decide +kernel)

theorem box000111111 : Box 219 74 480 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,480,32⟩ radix rowTop021 rowLow013 rowTop021_ok rowLow013_ok (by decide +kernel)

theorem box00100000 : Box 0 73 512 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,512,64⟩ radix rowTop001 rowLow017 rowTop001_ok rowLow017_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

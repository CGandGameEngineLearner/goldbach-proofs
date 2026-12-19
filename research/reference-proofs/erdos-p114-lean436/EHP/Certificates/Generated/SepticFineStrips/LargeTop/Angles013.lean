module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles009
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00110101010 : Box 219 18 800 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,18,800,32⟩ radix rowTop019 rowLow034 rowTop019_ok rowLow034_ok (by decide +kernel)

theorem box00110101011 : Box 237 19 800 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨237,19,800,32⟩ radix rowTop022 rowLow034 rowTop022_ok rowLow034_ok (by decide +kernel)

theorem box0011010110 : Box 256 37 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,768,32⟩ radix rowTop023 rowLow030 rowTop023_ok rowLow030_ok (by decide +kernel)

theorem box0011010111 : Box 256 37 800 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,800,32⟩ radix rowTop023 rowLow034 rowTop023_ok rowLow034_ok (by decide +kernel)

theorem box00110110000 : Box 146 36 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,832,16⟩ radix rowTop013 rowLow036 rowTop013_ok rowLow036_ok (by decide +kernel)

theorem box00110110001 : Box 146 36 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,848,16⟩ radix rowTop013 rowLow038 rowTop013_ok rowLow038_ok (by decide +kernel)

theorem box00110110010 : Box 182 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,832,16⟩ radix rowTop017 rowLow036 rowTop017_ok rowLow036_ok (by decide +kernel)

theorem box00110110011 : Box 182 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,848,16⟩ radix rowTop017 rowLow038 rowTop017_ok rowLow038_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

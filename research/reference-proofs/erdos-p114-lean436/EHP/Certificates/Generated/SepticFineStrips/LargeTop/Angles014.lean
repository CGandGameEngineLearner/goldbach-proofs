module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles010
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop006
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00110110100 : Box 146 36 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,864,16⟩ radix rowTop013 rowLow039 rowTop013_ok rowLow039_ok (by decide +kernel)

theorem box00110110101 : Box 146 36 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,880,16⟩ radix rowTop013 rowLow041 rowTop013_ok rowLow041_ok (by decide +kernel)

theorem box00110110110 : Box 182 37 864 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,864,16⟩ radix rowTop017 rowLow039 rowTop017_ok rowLow039_ok (by decide +kernel)

theorem box00110110111 : Box 182 37 880 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,880,16⟩ radix rowTop017 rowLow041 rowTop017_ok rowLow041_ok (by decide +kernel)

theorem box00110111000 : Box 219 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,832,16⟩ radix rowTop020 rowLow036 rowTop020_ok rowLow036_ok (by decide +kernel)

theorem box00110111001 : Box 219 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,37,848,16⟩ radix rowTop020 rowLow038 rowTop020_ok rowLow038_ok (by decide +kernel)

theorem box00110111010 : Box 256 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,832,16⟩ radix rowTop023 rowLow036 rowTop023_ok rowLow036_ok (by decide +kernel)

theorem box00110111011 : Box 256 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨256,37,848,16⟩ radix rowTop023 rowLow038 rowTop023_ok rowLow038_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

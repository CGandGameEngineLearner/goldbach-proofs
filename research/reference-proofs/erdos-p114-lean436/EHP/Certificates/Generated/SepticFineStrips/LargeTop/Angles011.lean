module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles007
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow013
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0011001010 : Box 0 36 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,864,32⟩ radix rowTop000 rowLow040 rowTop000_ok rowLow040_ok (by decide +kernel)

theorem box0011001011 : Box 36 37 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,864,32⟩ radix rowTop004 rowLow040 rowTop004_ok rowLow040_ok (by decide +kernel)

theorem box00110011000 : Box 73 36 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,832,16⟩ radix rowTop007 rowLow036 rowTop007_ok rowLow036_ok (by decide +kernel)

theorem box00110011001 : Box 73 36 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,848,16⟩ radix rowTop007 rowLow038 rowTop007_ok rowLow038_ok (by decide +kernel)

theorem box00110011010 : Box 109 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,832,16⟩ radix rowTop011 rowLow036 rowTop011_ok rowLow036_ok (by decide +kernel)

theorem box00110011011 : Box 109 37 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,848,16⟩ radix rowTop011 rowLow038 rowTop011_ok rowLow038_ok (by decide +kernel)

theorem box0011001110 : Box 73 36 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,864,32⟩ radix rowTop007 rowLow040 rowTop007_ok rowLow040_ok (by decide +kernel)

theorem box0011001111 : Box 109 37 864 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,864,32⟩ radix rowTop011 rowLow040 rowTop011_ok rowLow040_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

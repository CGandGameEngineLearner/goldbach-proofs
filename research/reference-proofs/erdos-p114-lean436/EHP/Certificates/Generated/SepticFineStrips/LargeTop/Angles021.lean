module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles017
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01001010110 : Box 36 37 1248 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1248,16⟩ radix rowTop004 rowLow067 rowTop004_ok rowLow067_ok (by decide +kernel)

theorem box01001010111 : Box 36 37 1264 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1264,16⟩ radix rowTop004 rowLow069 rowTop004_ok rowLow069_ok (by decide +kernel)

theorem box0100101100 : Box 73 36 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,1216,32⟩ radix rowTop007 rowLow064 rowTop007_ok rowLow064_ok (by decide +kernel)

theorem box0100101101 : Box 109 37 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,1216,32⟩ radix rowTop011 rowLow064 rowTop011_ok rowLow064_ok (by decide +kernel)

theorem box01001011100 : Box 73 36 1248 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,1248,16⟩ radix rowTop007 rowLow067 rowTop007_ok rowLow067_ok (by decide +kernel)

theorem box01001011101 : Box 73 36 1264 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,1264,16⟩ radix rowTop007 rowLow069 rowTop007_ok rowLow069_ok (by decide +kernel)

theorem box01001011110 : Box 109 37 1248 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,1248,16⟩ radix rowTop011 rowLow067 rowTop011_ok rowLow067_ok (by decide +kernel)

theorem box01001011111 : Box 109 37 1264 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,1264,16⟩ radix rowTop011 rowLow069 rowTop011_ok rowLow069_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

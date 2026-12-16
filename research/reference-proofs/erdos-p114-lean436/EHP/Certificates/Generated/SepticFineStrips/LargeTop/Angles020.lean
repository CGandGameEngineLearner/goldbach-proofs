module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles016
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow020
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow021
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow022
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow023

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0100100011 : Box 36 37 1184 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1184,32⟩ radix rowTop004 rowLow062 rowTop004_ok rowLow062_ok (by decide +kernel)

theorem box010010010 : Box 73 73 1152 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1152,32⟩ radix rowTop008 rowLow060 rowTop008_ok rowLow060_ok (by decide +kernel)

theorem box010010011 : Box 73 73 1184 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,1184,32⟩ radix rowTop008 rowLow062 rowTop008_ok rowLow062_ok (by decide +kernel)

theorem box01001010000 : Box 0 36 1216 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1216,16⟩ radix rowTop000 rowLow063 rowTop000_ok rowLow063_ok (by decide +kernel)

theorem box01001010001 : Box 0 36 1232 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1232,16⟩ radix rowTop000 rowLow066 rowTop000_ok rowLow066_ok (by decide +kernel)

theorem box0100101001 : Box 36 37 1216 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,1216,32⟩ radix rowTop004 rowLow064 rowTop004_ok rowLow064_ok (by decide +kernel)

theorem box01001010100 : Box 0 36 1248 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1248,16⟩ radix rowTop000 rowLow067 rowTop000_ok rowLow067_ok (by decide +kernel)

theorem box01001010101 : Box 0 36 1264 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,1264,16⟩ radix rowTop000 rowLow069 rowTop000_ok rowLow069_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

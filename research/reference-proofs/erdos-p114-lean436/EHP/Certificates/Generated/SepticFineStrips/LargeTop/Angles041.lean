module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles037
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop012
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop014
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow010
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow011
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow012

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box10101110 : Box 439 73 704 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨439,73,704,64⟩ radix rowTop036 rowLow027 rowTop036_ok rowLow027_ok (by decide +kernel)

theorem box10101111 : Box 512 74 704 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨512,74,704,64⟩ radix rowTop043 rowLow027 rowTop043_ok rowLow027_ok (by decide +kernel)

theorem box101100000 : Box 293 73 768 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,73,768,32⟩ radix rowTop025 rowLow030 rowTop025_ok rowLow030_ok (by decide +kernel)

theorem box1011000010 : Box 293 36 800 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,800,32⟩ radix rowTop024 rowLow034 rowTop024_ok rowLow034_ok (by decide +kernel)

theorem box1011000011 : Box 329 37 800 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,800,32⟩ radix rowTop028 rowLow034 rowTop028_ok rowLow034_ok (by decide +kernel)

theorem box10110001000 : Box 293 36 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,832,16⟩ radix rowTop024 rowLow036 rowTop024_ok rowLow036_ok (by decide +kernel)

theorem box10110001001 : Box 293 36 848 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨293,36,848,16⟩ radix rowTop024 rowLow038 rowTop024_ok rowLow038_ok (by decide +kernel)

theorem box10110001010 : Box 329 37 832 16 :=
  grid.covered_of_rows 7 1 table.height units ⟨329,37,832,16⟩ radix rowTop028 rowLow036 rowTop028_ok rowLow036_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles002
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop000
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop001
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001010000 : Box 0 36 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,640,64⟩ radix rowTop000 rowLow024 rowTop000_ok rowLow024_ok (by decide +kernel)

theorem box001010001 : Box 36 37 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,640,64⟩ radix rowTop004 rowLow024 rowTop004_ok rowLow024_ok (by decide +kernel)

theorem box001010010 : Box 73 36 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,640,64⟩ radix rowTop007 rowLow024 rowTop007_ok rowLow024_ok (by decide +kernel)

theorem box001010011 : Box 109 37 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,640,64⟩ radix rowTop011 rowLow024 rowTop011_ok rowLow024_ok (by decide +kernel)

theorem box001010100 : Box 0 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,73,704,32⟩ radix rowTop001 rowLow026 rowTop001_ok rowLow026_ok (by decide +kernel)

theorem box0010101010 : Box 0 36 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨0,36,736,32⟩ radix rowTop000 rowLow028 rowTop000_ok rowLow028_ok (by decide +kernel)

theorem box0010101011 : Box 36 37 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨36,37,736,32⟩ radix rowTop004 rowLow028 rowTop004_ok rowLow028_ok (by decide +kernel)

theorem box001010110 : Box 73 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,73,704,32⟩ radix rowTop008 rowLow026 rowTop008_ok rowLow026_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

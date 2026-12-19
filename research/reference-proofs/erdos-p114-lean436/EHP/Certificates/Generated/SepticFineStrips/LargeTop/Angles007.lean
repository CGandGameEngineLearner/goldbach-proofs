module

public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.Angles003
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop002
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow009
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop003
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop004
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow008
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckLow007
public import EHP.Certificates.Generated.SepticFineStrips.LargeTop.CheckTop005

@[expose] public section
namespace EHP.Certificates.SepticFineStrips.LargeTop
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0010101110 : Box 73 36 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨73,36,736,32⟩ radix rowTop007 rowLow028 rowTop007_ok rowLow028_ok (by decide +kernel)

theorem box0010101111 : Box 109 37 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨109,37,736,32⟩ radix rowTop011 rowLow028 rowTop011_ok rowLow028_ok (by decide +kernel)

theorem box00101100 : Box 146 73 640 64 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,640,64⟩ radix rowTop014 rowLow024 rowTop014_ok rowLow024_ok (by decide +kernel)

theorem box001011010 : Box 219 74 640 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,640,32⟩ radix rowTop021 rowLow023 rowTop021_ok rowLow023_ok (by decide +kernel)

theorem box001011011 : Box 219 74 672 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨219,74,672,32⟩ radix rowTop021 rowLow025 rowTop021_ok rowLow025_ok (by decide +kernel)

theorem box001011100 : Box 146 73 704 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,73,704,32⟩ radix rowTop014 rowLow026 rowTop014_ok rowLow026_ok (by decide +kernel)

theorem box0010111010 : Box 146 36 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨146,36,736,32⟩ radix rowTop013 rowLow028 rowTop013_ok rowLow028_ok (by decide +kernel)

theorem box0010111011 : Box 182 37 736 32 :=
  grid.covered_of_rows 7 1 table.height units ⟨182,37,736,32⟩ radix rowTop017 rowLow028 rowTop017_ok rowLow028_ok (by decide +kernel)

end EHP.Certificates.SepticFineStrips.LargeTop

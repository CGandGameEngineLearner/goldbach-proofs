module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Data
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop007

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00000000 : Box 0 64 0 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,0,12⟩ radix rowTop002 rowLow000 rowTop002_ok rowLow000_ok (by decide +kernel)

theorem box00000001 : Box 64 64 0 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,0,12⟩ radix rowTop009 rowLow000 rowTop009_ok rowLow000_ok (by decide +kernel)

theorem box00000010 : Box 0 64 12 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,12,12⟩ radix rowTop002 rowLow001 rowTop002_ok rowLow001_ok (by decide +kernel)

theorem box00000011 : Box 64 64 12 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,12,12⟩ radix rowTop009 rowLow001 rowTop009_ok rowLow001_ok (by decide +kernel)

theorem box00000100 : Box 128 64 0 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,0,12⟩ radix rowTop016 rowLow000 rowTop016_ok rowLow000_ok (by decide +kernel)

theorem box00000101 : Box 192 64 0 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,0,12⟩ radix rowTop023 rowLow000 rowTop023_ok rowLow000_ok (by decide +kernel)

theorem box00000110 : Box 128 64 12 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,12,12⟩ radix rowTop016 rowLow001 rowTop016_ok rowLow001_ok (by decide +kernel)

theorem box00000111 : Box 192 64 12 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,64,12,12⟩ radix rowTop023 rowLow001 rowTop023_ok rowLow001_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

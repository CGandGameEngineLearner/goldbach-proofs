module

public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.Angles011
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop004
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.SmallFourth.CheckLow006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.SmallFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0011011000 : Box 0 32 180 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,180,6⟩ radix rowTop001 rowLow022 rowTop001_ok rowLow022_ok (by decide +kernel)

theorem box0011011001 : Box 0 32 186 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,186,6⟩ radix rowTop001 rowLow024 rowTop001_ok rowLow024_ok (by decide +kernel)

theorem box0011011010 : Box 32 32 180 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,180,6⟩ radix rowTop005 rowLow022 rowTop005_ok rowLow022_ok (by decide +kernel)

theorem box0011011011 : Box 32 32 186 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,186,6⟩ radix rowTop005 rowLow024 rowTop005_ok rowLow024_ok (by decide +kernel)

theorem box001101110 : Box 64 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,180,12⟩ radix rowTop008 rowLow023 rowTop008_ok rowLow023_ok (by decide +kernel)

theorem box001101111 : Box 96 32 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,180,12⟩ radix rowTop012 rowLow023 rowTop012_ok rowLow023_ok (by decide +kernel)

theorem box00111000 : Box 128 64 144 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,144,12⟩ radix rowTop016 rowLow019 rowTop016_ok rowLow019_ok (by decide +kernel)

theorem box00111001 : Box 128 64 156 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨128,64,156,12⟩ radix rowTop016 rowLow020 rowTop016_ok rowLow020_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.SmallFourth

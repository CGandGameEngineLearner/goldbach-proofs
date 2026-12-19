module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles036
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow032
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow033
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow034
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0110111 : Box 64 64 648 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,648,24⟩ radix rowTop018 rowLow098 rowTop018_ok rowLow098_ok (by decide +kernel)

theorem box0111000 : Box 0 64 672 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,672,24⟩ radix rowTop003 rowLow099 rowTop003_ok rowLow099_ok (by decide +kernel)

theorem box0111001 : Box 0 64 696 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,64,696,24⟩ radix rowTop003 rowLow101 rowTop003_ok rowLow101_ok (by decide +kernel)

theorem box0111010 : Box 64 64 672 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,672,24⟩ radix rowTop018 rowLow099 rowTop018_ok rowLow099_ok (by decide +kernel)

theorem box0111011 : Box 64 64 696 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,64,696,24⟩ radix rowTop018 rowLow101 rowTop018_ok rowLow101_ok (by decide +kernel)

theorem box0111100 : Box 0 32 720 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,720,48⟩ radix rowTop002 rowLow103 rowTop002_ok rowLow103_ok (by decide +kernel)

theorem box0111101 : Box 32 32 720 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,720,48⟩ radix rowTop010 rowLow103 rowTop010_ok rowLow103_ok (by decide +kernel)

theorem box0111110 : Box 64 32 720 48 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,32,720,48⟩ radix rowTop017 rowLow103 rowTop017_ok rowLow103_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

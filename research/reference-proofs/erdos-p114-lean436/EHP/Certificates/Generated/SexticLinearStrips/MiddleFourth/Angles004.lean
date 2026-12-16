module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles000
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow004
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop004

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box0001111111 : Box 112 16 180 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,180,12⟩ radix rowTop028 rowLow014 rowTop028_ok rowLow014_ok (by decide +kernel)

theorem box0010000000 : Box 0 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,192,12⟩ radix rowTop001 rowLow016 rowTop001_ok rowLow016_ok (by decide +kernel)

theorem box0010000001 : Box 16 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,192,12⟩ radix rowTop006 rowLow016 rowTop006_ok rowLow016_ok (by decide +kernel)

theorem box001000001 : Box 0 32 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,204,12⟩ radix rowTop002 rowLow019 rowTop002_ok rowLow019_ok (by decide +kernel)

theorem box0010000100 : Box 32 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,192,12⟩ radix rowTop009 rowLow016 rowTop009_ok rowLow016_ok (by decide +kernel)

theorem box0010000101 : Box 48 16 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,192,12⟩ radix rowTop013 rowLow016 rowTop013_ok rowLow016_ok (by decide +kernel)

theorem box0010000110 : Box 32 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,16,204,12⟩ radix rowTop009 rowLow019 rowTop009_ok rowLow019_ok (by decide +kernel)

theorem box0010000111 : Box 48 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨48,16,204,12⟩ radix rowTop013 rowLow019 rowTop013_ok rowLow019_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

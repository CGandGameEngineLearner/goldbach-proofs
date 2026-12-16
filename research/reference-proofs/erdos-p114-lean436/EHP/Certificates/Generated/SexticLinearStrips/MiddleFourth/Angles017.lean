module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles013
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow020
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box001111100 : Box 96 16 336 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,336,24⟩ radix rowTop024 rowLow053 rowTop024_ok rowLow053_ok (by decide +kernel)

theorem box001111101 : Box 112 16 336 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,336,24⟩ radix rowTop028 rowLow053 rowTop028_ok rowLow053_ok (by decide +kernel)

theorem box0011111100 : Box 96 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,360,12⟩ radix rowTop024 rowLow056 rowTop024_ok rowLow056_ok (by decide +kernel)

theorem box0011111101 : Box 96 16 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,16,372,12⟩ radix rowTop024 rowLow060 rowTop024_ok rowLow060_ok (by decide +kernel)

theorem box0011111110 : Box 112 16 360 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,360,12⟩ radix rowTop028 rowLow056 rowTop028_ok rowLow056_ok (by decide +kernel)

theorem box0011111111 : Box 112 16 372 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,372,12⟩ radix rowTop028 rowLow060 rowTop028_ok rowLow060_ok (by decide +kernel)

theorem box010000000000 : Box 0 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,384,6⟩ radix rowTop000 rowLow062 rowTop000_ok rowLow062_ok (by decide +kernel)

theorem box010000000001 : Box 8 8 384 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨8,8,384,6⟩ radix rowTop004 rowLow062 rowTop004_ok rowLow062_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles009
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow017
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop003
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow019

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box00110111 : Box 96 32 312 24 :=
  grid.covered_of_rows 6 1 table.height units ⟨96,32,312,24⟩ radix rowTop025 rowLow050 rowTop025_ok rowLow050_ok (by decide +kernel)

theorem box001110000 : Box 0 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,32,336,12⟩ radix rowTop002 rowLow052 rowTop002_ok rowLow052_ok (by decide +kernel)

theorem box0011100010 : Box 0 16 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,348,12⟩ radix rowTop001 rowLow054 rowTop001_ok rowLow054_ok (by decide +kernel)

theorem box0011100011 : Box 16 16 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,348,12⟩ radix rowTop006 rowLow054 rowTop006_ok rowLow054_ok (by decide +kernel)

theorem box001110010 : Box 32 32 336 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,336,12⟩ radix rowTop010 rowLow052 rowTop010_ok rowLow052_ok (by decide +kernel)

theorem box001110011 : Box 32 32 348 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,32,348,12⟩ radix rowTop010 rowLow054 rowTop010_ok rowLow054_ok (by decide +kernel)

theorem box00111010000 : Box 0 16 360 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,360,6⟩ radix rowTop001 rowLow055 rowTop001_ok rowLow055_ok (by decide +kernel)

theorem box001110100010 : Box 0 8 366 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,8,366,6⟩ radix rowTop000 rowLow058 rowTop000_ok rowLow058_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles018
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop000
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow025
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop001
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop002
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow026

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box01000010000 : Box 0 16 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,408,6⟩ radix rowTop001 rowLow071 rowTop001_ok rowLow071_ok (by decide +kernel)

theorem box01000010001 : Box 0 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,414,6⟩ radix rowTop001 rowLow075 rowTop001_ok rowLow075_ok (by decide +kernel)

theorem box010000100100 : Box 16 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,8,408,6⟩ radix rowTop005 rowLow071 rowTop005_ok rowLow071_ok (by decide +kernel)

theorem box010000100101 : Box 24 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨24,8,408,6⟩ radix rowTop007 rowLow071 rowTop007_ok rowLow071_ok (by decide +kernel)

theorem box01000010011 : Box 16 16 414 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,414,6⟩ radix rowTop006 rowLow075 rowTop006_ok rowLow075_ok (by decide +kernel)

theorem box0100001010 : Box 0 16 420 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨0,16,420,12⟩ radix rowTop001 rowLow079 rowTop001_ok rowLow079_ok (by decide +kernel)

theorem box0100001011 : Box 16 16 420 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨16,16,420,12⟩ radix rowTop006 rowLow079 rowTop006_ok rowLow079_ok (by decide +kernel)

theorem box010000110000 : Box 32 8 408 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨32,8,408,6⟩ radix rowTop008 rowLow071 rowTop008_ok rowLow071_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

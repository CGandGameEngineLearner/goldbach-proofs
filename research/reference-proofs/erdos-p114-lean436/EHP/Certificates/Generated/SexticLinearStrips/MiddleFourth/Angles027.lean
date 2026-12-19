module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles023
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow022
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop009
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow021
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow023
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow024
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop006

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box010001011011 : Box 104 8 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨104,8,402,6⟩ radix rowTop026 rowLow068 rowTop026_ok rowLow068_ok (by decide +kernel)

theorem box01000101110 : Box 112 16 396 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,396,6⟩ radix rowTop028 rowLow065 rowTop028_ok rowLow065_ok (by decide +kernel)

theorem box01000101111 : Box 112 16 402 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨112,16,402,6⟩ radix rowTop028 rowLow068 rowTop028_ok rowLow068_ok (by decide +kernel)

theorem box0100011000000 : Box 64 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,408,3⟩ radix rowTop015 rowLow070 rowTop015_ok rowLow070_ok (by decide +kernel)

theorem box0100011000001 : Box 64 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,411,3⟩ radix rowTop015 rowLow073 rowTop015_ok rowLow073_ok (by decide +kernel)

theorem box0100011000010 : Box 72 8 408 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,408,3⟩ radix rowTop019 rowLow070 rowTop019_ok rowLow070_ok (by decide +kernel)

theorem box0100011000011 : Box 72 8 411 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨72,8,411,3⟩ radix rowTop019 rowLow073 rowTop019_ok rowLow073_ok (by decide +kernel)

theorem box0100011000100 : Box 64 8 414 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨64,8,414,3⟩ radix rowTop015 rowLow074 rowTop015_ok rowLow074_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

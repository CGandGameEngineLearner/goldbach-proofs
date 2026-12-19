module

public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.Angles062
public import EHP.Certificates.StripRowCover
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop018
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow005
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow006
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop019
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop015
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow007
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckTop016
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow008
public import EHP.Certificates.Generated.SexticLinearStrips.MiddleFourth.CheckLow009

@[expose] public section
namespace EHP.Certificates.SexticLinearStrips.MiddleFourth
open FineStrip

set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 50000

theorem box110100010 : Box 224 32 192 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,32,192,12⟩ radix rowTop055 rowLow016 rowTop055_ok rowLow016_ok (by decide +kernel)

theorem box1101000110 : Box 224 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨224,16,204,12⟩ radix rowTop054 rowLow019 rowTop054_ok rowLow019_ok (by decide +kernel)

theorem box1101000111 : Box 240 16 204 12 :=
  grid.covered_of_rows 6 1 table.height units ⟨240,16,204,12⟩ radix rowTop058 rowLow019 rowTop058_ok rowLow019_ok (by decide +kernel)

theorem box110100100000 : Box 192 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,216,6⟩ radix rowTop045 rowLow022 rowTop045_ok rowLow022_ok (by decide +kernel)

theorem box110100100001 : Box 200 8 216 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,216,6⟩ radix rowTop049 rowLow022 rowTop049_ok rowLow022_ok (by decide +kernel)

theorem box1101001000100 : Box 192 8 222 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,222,3⟩ radix rowTop045 rowLow025 rowTop045_ok rowLow025_ok (by decide +kernel)

theorem box1101001000101 : Box 192 8 225 3 :=
  grid.covered_of_rows 6 1 table.height units ⟨192,8,225,3⟩ radix rowTop045 rowLow027 rowTop045_ok rowLow027_ok (by decide +kernel)

theorem box110100100011 : Box 200 8 222 6 :=
  grid.covered_of_rows 6 1 table.height units ⟨200,8,222,6⟩ radix rowTop049 rowLow026 rowTop049_ok rowLow026_ok (by decide +kernel)

end EHP.Certificates.SexticLinearStrips.MiddleFourth

import DirectData
import ScaledLiteral
import ProfileTape1positive
import ScaledEntries
import DirectSound
import ProfileTape1positiveFormula
import ProfileNumbers
import ProfileG0R28N12Batch_L1_0
import ProfileG0R28N12Batch_L1_3
import ProfileG0R28N12Batch_L1_4
import ProfileG0R28N12Batch_L2_1
import ProfileG0R28N12Batch_L3_2
import ProfileG0R28N12Batch_L4_4
import ProfileG0R28N12Batch_L4_5
import ProfileG0R28N12Batch_L4_6
open ScaledGrid
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem checked36 : Checked check36 0 185 := (Checked.join (Checked.join row36Part0 row36Part48) (Checked.join row36Part96 row36Part144))
theorem checked37 : Checked check37 0 185 := (Checked.join (Checked.join row37Part0 row37Part48) (Checked.join row37Part96 row37Part144))
theorem checked38 : Checked check38 0 185 := (Checked.join (Checked.join row38Part0 row38Part48) (Checked.join row38Part96 row38Part144))
theorem checked39 : Checked check39 0 185 := (Checked.join (Checked.join row39Part0 row39Part48) (Checked.join row39Part96 row39Part144))
end ProfileG0R28N12
open ScaledGrid ExpLookup
namespace ProfileG0R28N12
set_option maxHeartbeats 0
set_option maxRecDepth 65536
theorem expOK (i : Nat) (hi : i < 154) : ExpEntry (etab.fetch i) :=
  expTest_sound (bank.fetch_checked bankOk) bankIds.fetch etab.fetch i (ee i (Nat.zero_le _) hi)
end ProfileG0R28N12
